/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Foundations

/-! # Program texts: bindings and the names handed on, jumps, positions, classical texts -/

namespace Crypto

mutual
/-- No text that is called, here or in the code of a binding, is handed a classical name in `n`. -/
@[expose] public def Prog.Withholds {Ω Ξ : Type} (n : Ω → Prop) : Prog Ω Ξ → Prop
  | .nil => True
  | .cons (.call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) _ _ _ h hq _) _) P =>
      (∀ o, (h o).Withholds n n) ∧ (∀ o, (hq o).Withholds n ⊥) ∧ P.Withholds n
  | .cons (.call (.name _) _) P | .cons (.atom _) P | .cons (.aje ..) P | .cons (.qgate ..) P | .cons (.measure ..) P
  | .cons (.qcall ..) P | .cons (.jmp _) P | .cons (.jz ..) P => P.Withholds n
/-- The same for a binding, which hands on no name in `m`. -/
@[expose] public def Binding.Withholds {Ω Ξ : Type} (n : Ω → Prop) {N : Type} (m : N → Prop) : Binding Ω Ξ N → Prop
  | .code P => P.Withholds n
  | .same o => ¬m o
end

mutual
public theorem Prog.withholds_bot {Ω Ξ : Type} : (P : Prog Ω Ξ) → P.Withholds ⊥
  | .nil => trivial
  | .cons (.call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) _ _ _ h hq _) _) P =>
    ⟨fun o => (h o).withholds_bot, fun o => (hq o).withholds_bot, P.withholds_bot⟩
  | .cons (.call (.name _) _) P | .cons (.atom _) P | .cons (.aje ..) P | .cons (.qgate ..) P | .cons (.measure ..) P
  | .cons (.qcall ..) P | .cons (.jmp _) P | .cons (.jz ..) P => P.withholds_bot
theorem Binding.withholds_bot {Ω Ξ N : Type} : (b : Binding Ω Ξ N) → b.Withholds ⊥ ⊥
  | .code P => P.withholds_bot
  | .same _ => id
end

/-- The position to which the instruction may jump. -/
@[expose] public def Instr.target {Ω Ξ : Type} : Instr Ω Ξ → Option ℕ
  | .aje _ _ t | .jmp t | .jz _ t => some t
  | _ => none

/-- The instructions of `P`, then those of `Q`. -/
@[expose] public def Prog.append {Ω Ξ : Type} : Prog Ω Ξ → Prog Ω Ξ → Prog Ω Ξ
  | .nil, Q => Q
  | .cons i P, Q => .cons i (P.append Q)

/-- The code of a binding, if any, has no quantum instruction. -/
public abbrev Binding.Classical {Ω Ξ N : Type} (b : Binding Ω Ξ N) : Prop := Prog.bindingClassical b = true

namespace Prog

variable {Ω Ξ : Type}

public theorem at?_eq_none_iff {P : Prog Ω Ξ} {pc : ℕ} : P.at? pc = none ↔ P.size ≤ pc :=
  match P, pc with
  | .nil, _ => ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩
  | .cons _ _, 0 => ⟨nofun, nofun⟩
  | .cons _ P, pc + 1 => (at?_eq_none_iff (P := P) (pc := pc)).trans Nat.succ_le_succ_iff.symm

public theorem at?_some_lt {P : Prog Ω Ξ} {pc : ℕ} {i : Instr Ω Ξ} (h : P.at? pc = some i) : pc < P.size :=
  Nat.lt_of_not_le fun h' => nomatch h.symm.trans (at?_eq_none_iff.2 h')

/-- The program from position `n` on. -/
@[expose] public protected def drop : Prog Ω Ξ → ℕ → Prog Ω Ξ
  | P, 0 => P
  | .nil, _ + 1 => .nil
  | .cons _ P, n + 1 => P.drop n
termination_by structural _ n => n

public theorem drop_add (P : Prog Ω Ξ) (m n : ℕ) : P.drop (m + n) = (P.drop m).drop n := by
  fun_induction P.drop m with
  | case1 => rw [Nat.zero_add]
  | case2 => cases n <;> rfl
  | case3 _ _ _ ih => rwa [Nat.succ_add, Prog.drop]

public theorem at?_eq (P : Prog Ω Ξ) (n : ℕ) : P.at? n = (P.drop n).at? 0 := by
  fun_induction P.drop n <;> simp [at?, *]

public theorem at?_of_drop {P rest : Prog Ω Ξ} {pc i} (h : P.drop pc = .cons i rest) : P.at? pc = some i := by
  rw [at?_eq, h]; rfl

/-- The instructions in order. -/
@[expose] public def toList : Prog Ω Ξ → List (Instr Ω Ξ)
  | .nil => []
  | .cons i P => i :: P.toList

public theorem length_toList : (P : Prog Ω Ξ) → P.toList.length = P.size
  | .nil => rfl
  | .cons _ P => congrArg (· + 1) (length_toList P)

public theorem getElem?_toList : (P : Prog Ω Ξ) → (n : ℕ) → P.toList[n]? = P.at? n
  | .nil, _ => rfl
  | .cons _ _, 0 => rfl
  | .cons _ P, n + 1 => getElem?_toList P n

public theorem toList_foldr {l : List (Instr Ω Ξ)} (P : Prog Ω Ξ) : (l.foldr .cons P).toList = l ++ P.toList := by
  induction l <;> simp [toList, *]

public theorem foldr_toList (Q : Prog Ω Ξ) : (P : Prog Ω Ξ) → P.toList.foldr .cons Q = P.append Q
  | .nil => rfl
  | .cons i P => congrArg (cons i) (foldr_toList Q P)

public theorem at?_append (Q : Prog Ω Ξ) : (P : Prog Ω Ξ) → ∀ pc < P.size, (P.append Q).at? pc = P.at? pc
  | .cons .., 0, _ => rfl
  | .cons _ P, pc + 1, lt => at?_append Q P pc (Nat.lt_of_succ_lt_succ lt)

public theorem size_append (Q : Prog Ω Ξ) : (P : Prog Ω Ξ) → (P.append Q).size = P.size + Q.size
  | .nil => (Nat.zero_add _).symm
  | .cons _ P => (congrArg (· + 1) (size_append Q P)).trans (Nat.add_right_comm ..)

public theorem length_append (Q : Prog Ω Ξ) : (P : Prog Ω Ξ) → (P.append Q).length = P.length + Q.length
  | .nil => (Nat.zero_add _).symm
  | .cons i P => by
    rcases i with _ | _ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _ <;>
      simp only [append, length, length_append Q P, Nat.add_assoc]

@[simp] public theorem bindingLength_code {N : Type} (P : Prog Ω Ξ) :
    bindingLength (Binding.code P : Binding Ω Ξ N) = P.length := by
  rw [bindingLength]

@[simp] public theorem bindingLength_same {N : Type} (o : N) :
    bindingLength (Binding.same o : Binding Ω Ξ N) = 1 := by
  rw [bindingLength]

/-- The text has no quantum instruction. -/
public abbrev Classical (P : Prog Ω Ξ) : Prop := P.classical = true

@[simp] public theorem classical_code {N : Type} {P : Prog Ω Ξ} :
    (Binding.code P : Binding Ω Ξ N).Classical ↔ P.Classical := by
  rw [Binding.Classical, bindingClassical]

@[simp] public theorem classical_same {N : Type} {o : N} : (Binding.same o : Binding Ω Ξ N).Classical := by
  rw [Binding.Classical, bindingClassical]

public theorem classical_text {Ω' Ξ' : Type} [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] {wid emb}
    {A : Prog Ω' Ξ'} {h : Ω' → Binding Ω Ξ Ω} {hq fr r P} : (cons (.call (.text wid emb A h hq fr) r) P).Classical ↔
      fr.k = none ∧ A.Classical ∧ (∀ o, (h o).Classical) ∧ P.Classical := by
  simp [Classical, Binding.Classical, Prog.classical, and_assoc]

theorem classical_cons {i : Instr Ω Ξ} {P : Prog Ω Ξ} :
    (cons i P).classical = ((cons i nil).classical && P.classical) := by
  rcases i with _ | _ | ⟨_ | _⟩ | _ | _ | _ | _ | _ <;> first | rfl | exact congrArg (· && _) (Bool.and_true _).symm

public theorem length_at? {Q : Prog Ω Ξ} {j i} (hi : Q.at? j = some i) : (cons i nil).length ≤ Q.length := by
  induction j generalizing Q with
  | zero =>
    obtain _ | ⟨i', Q⟩ := Q <;> cases hi
    rcases i with _ | _ | ⟨_ | _⟩ | _ | _ | _ | _ | _ <;> simp [length]
  | succ j ih =>
    obtain _ | ⟨i', Q⟩ := Q
    · cases hi
    · refine (ih (Q := Q) hi).trans ?_
      rcases i' with _ | _ | ⟨_ | _⟩ | _ | _ | _ | _ | _ <;> simp [length]

/-- Each instruction of a classical text is classical. -/
public theorem Classical.at? {P : Prog Ω Ξ} {pc : ℕ} {i : Instr Ω Ξ} (h : P.Classical)
    (hi : P.at? pc = some i) : (cons i nil).Classical := by
  induction pc generalizing P with
  | zero | succ _ ih =>
    obtain _ | ⟨j, P⟩ := P
    · cases hi
    rw [Classical, classical_cons, Bool.and_eq_true] at h
    first | exact Option.some.inj hi ▸ h.1 | exact ih h.2 hi

end Prog

end Crypto
