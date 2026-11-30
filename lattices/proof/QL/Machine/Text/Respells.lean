/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Guest.Clocked
public import QL.Machine.Text.Append
public import QL.Machine.Text.Withheld

/-! # Texts that are spelled anew, instruction by instruction -/

public section

namespace QL

open Crypto Prog

variable {Ω Ω' Ω'' Ξ : Type}

/-- `φ` translates instruction by instruction and leaves jumps alone. -/
structure Respells (φ : Prog Ω Ξ → Prog Ω' Ξ) (f : Ω → Option Ω') : Prop extends Prog.Respells φ f where
  jumps i : (∀ k, φ (.cons (i.later k) .nil) = (φ (.cons i .nil)).later k) ∧
    flat (φ (.cons i .nil)) = flat (.cons i .nil)

namespace Respells

protected theorem id : Respells (id : Prog Ω Ξ → Prog Ω Ξ) some := by
  refine ⟨⟨rfl, fun i => ⟨i, fun _ => rfl⟩, fun _ _ _ h hq _ _ _ _ => ?_⟩, fun _ => ⟨fun _ => rfl, rfl⟩⟩
  simp only [id]
  congr 3 <;> funext o
  exacts [by cases h o <;> rfl, by cases hq o <;> rfl]

theorem mapNames (f : Ω → Ω') : Respells (Prog.mapNames (Ξ := Ξ) f id) (some ∘ f) :=
  ⟨.mapNames f, by rintro (_ | _ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _) <;> exact ⟨fun _ => rfl, rfl⟩⟩

theorem renameCalls (f : Ω → Option Ω') : Respells (renameCalls (Ξ := Ξ) f) f := by
  refine ⟨⟨by rw [QL.renameCalls], ?_, fun _ _ _ h hq _ _ _ kept => ?_⟩, ?_⟩
  · rintro (_ | _ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _) <;> exact ⟨_, fun _ => by rw [QL.renameCalls]⟩
  · have named o : (∃ P, h o = .code P) ∨ ∃ o₀ o₁, h o = .same o₀ ∧ f o₀ = some o₁ := by
      rcases e : h o with _ | o₀
      exacts [.inl ⟨_, rfl⟩, .inr ⟨o₀, (Option.ne_none_iff_exists'.1 (kept o _ e)).imp fun _ => .intro rfl⟩]
    have alone o : (handedOn (h o)).all fun o' => (f o').isSome := by
      obtain ⟨_, e⟩ | ⟨_, _, e, e'⟩ := named o <;> simp [handedOn, *]
    simp only [QL.renameCalls, alone, implies_true, ite_true]
    congr 3 <;> funext o
    · obtain ⟨_, e⟩ | ⟨_, _, e, e'⟩ := named o <;> simp [renameBound, Binding.respell, *]
    · cases hq o <;> simp [renameBound, Binding.respell]
  · rintro (_ | _ | ⟨o | _, _⟩ | _ | _ | _ | _ | _) <;> simp only [Instr.later, QL.renameCalls]
    case call.name => cases f o <;> exact ⟨fun _ => rfl, rfl⟩
    all_goals exact ⟨fun _ => rfl, rfl⟩

theorem louder : Respells (Machine.louder : Prog Ω Ξ → _) (some ∘ some) := by
  refine ⟨⟨by rw [Machine.louder], ?_, fun _ _ _ h hq _ _ _ _ => ?_⟩, ?_⟩
  · rintro (_ | _ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _) <;> exact ⟨_, fun _ => by rw [Machine.louder]⟩
  · rw [Machine.louder]
    congr 3 <;> funext o
    exacts [by cases h o <;> rfl, by cases hq o <;> rfl]
  · rintro (u | _ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _) <;> simp only [Instr.later, Machine.louder]
    case atom => fun_cases Machine.voiced (Ω := Ω) (Ξ := Ξ) u <;> exact ⟨fun _ => rfl, rfl⟩
    all_goals exact ⟨fun _ => rfl, rfl⟩

variable {φ : Prog Ω Ξ → Prog Ω' Ξ} {f : Ω → Option Ω'} (hφ : Respells φ f)
include hφ

/-- One instruction for each instruction. -/
private theorem single (i : Instr Ω Ξ) : ∃ i', φ (.cons i .nil) = .cons i' .nil ∧ ∀ P, φ (.cons i P) = .cons i' (φ P) :=
  (hφ.cons i).imp fun _ e => ⟨by rw [e, hφ.nil], e⟩

theorem comp {ψ : Prog Ω' Ξ → Prog Ω'' Ξ} {g} (hψ : Respells ψ g) :
    Respells (fun P => ψ (φ P)) fun o => (f o).bind g := by
  refine ⟨hφ.toRespells.comp hψ.toRespells, fun i => ?_⟩
  obtain ⟨moved, plain⟩ := hφ.jumps i
  obtain ⟨i', e, -⟩ := hφ.single i
  simp only [moved, ← plain, e]
  exact hψ.jumps i'

theorem size : (P : Prog Ω Ξ) → (φ P).size = P.size
  | .nil => by rw [hφ.nil]; rfl
  | .cons i P => by
    obtain ⟨_, e⟩ := hφ.cons i
    rw [e, Prog.size, Prog.size, size P]

theorem later (k : ℕ) : (P : Prog Ω Ξ) → φ (P.later k) = (φ P).later k
  | .nil => by rw [Prog.later, hφ.nil, Prog.later]
  | .cons i P => by
    obtain ⟨_, one, e⟩ := hφ.single i
    rw [Prog.later, hφ.cons_eq, (hφ.jumps i).1, later k P, one, e]
    rfl

theorem append (Q : Prog Ω Ξ) : (P : Prog Ω Ξ) → φ (P.append Q) = (φ P).append (φ Q)
  | .nil => by rw [hφ.nil]; rfl
  | .cons i P => by
    obtain ⟨_, e⟩ := hφ.cons i
    rw [Prog.append, e, e, Prog.append, append Q P]

theorem andThen (P Q : Prog Ω Ξ) : φ (P.andThen Q) = (φ P).andThen (φ Q) := by
  rw [Prog.andThen, Prog.andThen, hφ.append, hφ.later, hφ.size]

theorem chain (Ps : List (Prog Ω Ξ)) : φ (chain Ps) = chain (Ps.map φ) := by
  induction Ps with
  | nil => exact hφ.nil
  | cons P Ps ih => exact (hφ.andThen ..).trans (congrArg _ ih)

theorem flat : (P : Prog Ω Ξ) → (φ P).flat = P.flat
  | .nil => by rw [hφ.nil]; rfl
  | .cons i P => by
    have head {Ω : Type} (i : Instr Ω Ξ) (P) : Prog.flat (.cons i P) = (Prog.flat (.cons i .nil) && P.flat) := by
      rcases i with _ | _ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _ <;> rfl
    obtain ⟨_, one, e⟩ := hφ.single i
    rw [e, head, ← one, (hφ.jumps i).2, flat P, ← head]

omit hφ in
mutual
/-- A name that is handed on was handed on before, if no such name is dropped. -/
theorem withholds (hφ : Respells φ f) {n n'} (back : ∀ o o', f o = some o' → n' o' → n o) : (P : Prog Ω Ξ) →
    P.Withholds (f · = none) → P.Withholds n → (φ P).Withholds n'
  | .nil, _, _ => hφ.nil ▸ trivial
  | .cons (.call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) _ _ _ h hq _) _) P, kept, own => by
    rw [hφ.text _ _ _ _ _ _ _ _ fun o _ e => by simpa only [e, Binding.Withholds] using kept.1 o]
    exact ⟨fun o => withholds_respell hφ back back (h o) (kept.1 o) (own.1 o),
      fun o => withholds_respell hφ back (fun _ _ _ => id) (hq o) (kept.2.1 o) (own.2.1 o),
      withholds hφ back P kept.2.2 own.2.2⟩
  | .cons (.call (.name _) _) P, kept, own | .cons (.atom _) P, kept, own | .cons (.aje ..) P, kept, own
  | .cons (.qgate ..) P, kept, own | .cons (.measure ..) P, kept, own | .cons (.qcall ..) P, kept, own
  | .cons (.jmp _) P, kept, own | .cons (.jz ..) P, kept, own => by
    rw [hφ.cons_eq]
    exact withholds_append_of_flat (withholds hφ back P kept own) _ (hφ.flat _)
private theorem withholds_respell (hφ : Respells φ f) {n n'} (back : ∀ o o', f o = some o' → n' o' → n o) {N N' : Type}
    {g : N → Option N'} {k m m'} (back' : ∀ o o', g o = some o' → m' o' → m o) : (b : Binding Ω Ξ N) →
    b.Withholds (f · = none) k → b.Withholds n m → (b.respell φ g).Withholds n' m'
  | .code P, kept, own => withholds hφ back P kept own
  | .same o, _, own => by
    rw [Binding.respell]
    cases e : g o
    exacts [trivial, mt (back' _ _ e) own]
end

omit hφ in
mutual
/-- Two spellings that agree on the instructions that call no text and on the names that are handed on. -/
theorem ext (hφ : Respells φ f) {ψ g n} (hψ : Respells ψ g) (names : ∀ o, ¬n o → f o ≠ none ∧ f o = g o)
    (same : ∀ i, Prog.flat (.cons i .nil) → φ (.cons i .nil) = ψ (.cons i .nil)) :
    (P : Prog Ω Ξ) → P.Withholds n → φ P = ψ P
  | .nil, _ => hφ.nil.trans hψ.nil.symm
  | .cons (.call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) _ _ _ h hq _) _) P, own => by
    have kept o o' (e : h o = .same o') := names o' (by simpa only [e, Binding.Withholds] using own.1 o)
    rw [hφ.text _ _ _ _ _ _ _ _ fun o o' e => (kept o o' e).1,
      hψ.text _ _ _ _ _ _ _ _ fun o o' e => (kept o o' e).2 ▸ (kept o o' e).1, ext hφ hψ names same P own.2.2,
      funext fun o => respell_ext hφ hψ names same (fun o out => (names o out).2) (h o) (own.1 o),
      funext fun o => respell_ext hφ hψ names same (fun _ _ => rfl) (hq o) (own.2.1 o)]
  | .cons (.call (.name _) _) P, own | .cons (.atom _) P, own | .cons (.aje ..) P, own | .cons (.qgate ..) P, own
  | .cons (.measure ..) P, own | .cons (.qcall ..) P, own | .cons (.jmp _) P, own | .cons (.jz ..) P, own => by
    rw [hφ.cons_eq, hψ.cons_eq, same _ rfl, ext hφ hψ names same P own]
private theorem respell_ext (hφ : Respells φ f) {ψ g n} (hψ : Respells ψ g) (names : ∀ o, ¬n o → f o ≠ none ∧ f o = g o)
    (same : ∀ i, Prog.flat (.cons i .nil) → φ (.cons i .nil) = ψ (.cons i .nil)) {N N' : Type} {k k' : N → Option N'}
    {m} (handed : ∀ o, ¬m o → k o = k' o) : (b : Binding Ω Ξ N) → b.Withholds n m → b.respell φ k = b.respell ψ k'
  | .code P, own => congrArg Binding.code (ext hφ hψ names same P own)
  | .same o, own => congrArg (Binding.sameOr .nil) (handed o own)
end

end Respells

end QL
