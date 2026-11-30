/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Memory.Array.Basic
public import QL.Run.Long.Stack.Basic

/-! # The time of an access to an array -/

public section

namespace QL

section
variable {α : Type}

/-- The answers of an array are written as its interface says. -/
local instance Mem.encAnswer [Enc α] (q : ArrQ α) : Enc ((arrSig α).Answer q) := InterfaceCode.a (S := arrSig α) q

/-- The answers of an array are short if the objects in its cells are. -/
theorem leafCount_le_of_arrAns [Enc α] {ok : α → Prop} {w : ℕ} (short : ∀ a, ok a → leafCount a ≤ w) :
    ∀ {q : ArrQ α} {o}, arrAns ok q o → leafCount o ≤ w + 2
  | .get _, none, _ => Nat.le_add_left ..
  | .get _, some a, h => (Nat.add_comm ..).trans_le (Nat.add_le_add_right (short a (h a rfl)) 2)
  | .set .., _, _ => le_add_left one_le_two

end

attribute [local instance] Mem.encAnswer

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {α : Γ.ι → Type} [∀ i, Enc (α i)]
  {ans : ∀ i, AllowedAnswers (S i)} {ok : ∀ i, α i → Prop} {p : Γ.ι → ℕ} {pace : Pace}

theorem feas_get (hp : Poly Γ p) (small : Small Γ α ok) :
    Feas Γ (fun i => (ans i).add (arrAns (ok i))) fun i => .get (p i) :=
  have ⟨_, hm, short⟩ := small
  .ask (Poly.inr (α := fun _ => Unit) (hp.mk (Poly.none (α := α))))
    (.of_le (hm.add (.const 2)) fun i _ => leafCount_le_of_arrAns (short i) (q := .get (p i)))

theorem feas_set {a : ∀ i, α i} (hp : Poly Γ p) (ha : Poly Γ a) :
    Feas Γ (fun i => (ans i).add (arrAns (ok i))) fun i => .set (p i) (a i) :=
  .ask (Poly.inr (α := fun _ => Unit) (hp.mk ha.some)) (.of_le (.const 1) fun _ _ _ => le_rfl)

variable {T : Γ.ι → Interface} [∀ i, InterfaceCode (T i)] {ans' : ∀ i, AllowedAnswers (T i)} {q : ∀ i, ArrQ (α i)}
  {n : Γ.ι → ℕ} {h : ∀ i, ∀ q : ArrQ (α i), Alg (T i) ((arrSig (α i)).Answer q)}

private theorem Feas.of_get (hq : Poly Γ q) (e : ∀ i, q i = .get (n i))
    (get : Poly Γ n → Feas Γ ans' fun i => h i (.get (n i))) : Feas Γ ans' fun i => h i (q i) := by
  obtain rfl : q = fun i => .get (n i) := funext e
  have parts : Poly Γ fun i => (n i, (none : Option (α i))) := hq.of_enc fun _ => rfl
  exact get parts.fst

private theorem Feas.of_set {x : ∀ i, α i} (hq : Poly Γ q) (e : ∀ i, q i = .set (n i) (x i))
    (set : Poly Γ n → Poly Γ x → Feas Γ ans' fun i => h i (.set (n i) (x i))) : Feas Γ ans' fun i => h i (q i) := by
  obtain rfl : q = fun i => .set (n i) (x i) := funext e
  have parts : Poly Γ fun i => (n i, true, x i) := hq.of_enc fun _ => rfl
  poly

/-- Reads and writes are treated separately. -/
theorem Feas.access (hq : Poly Γ q)
    (get : ∀ {R : Γ.ι → Prop} {n : (Γ.sub R).ι → ℕ}, Poly (Γ.sub R) n →
      Feas (Γ.sub R) (fun j => ans' j.1) fun j => h j.1 (.get (n j)))
    (set : ∀ {R : Γ.ι → Prop} {n : (Γ.sub R).ι → ℕ} {x : ∀ j : (Γ.sub R).ι, α j.1},
      Poly (Γ.sub R) n → Poly (Γ.sub R) x →
      Feas (Γ.sub R) (fun j => ans' j.1) fun j => h j.1 (.set (n j) (x j))) : Feas Γ ans' fun i => h i (q i) := by
  have mark : Poly Γ fun i => (enc (q i)).tl.hd := (Poly.val_tl hq).val_hd
  refine .cond (R := fun i => ∃ n x, q i = .set n x) (R' := fun i => ∃ n, q i = .get n) mark.1 (fun i => ?_) ?_ ?_
  · beta_reduce
    cases q i
    exacts [.inr ⟨⟨_, rfl⟩, rfl⟩, .inl ⟨⟨_, _, rfl⟩, nofun⟩]
  · choose n x e using fun j : (Γ.sub fun i => ∃ n x, q i = .set n x).ι => j.2
    exact .of_set (h := fun j : (Γ.sub _).ι => h j.1) hq.weakenSub e set
  · choose n e using fun j : (Γ.sub fun i => ∃ n, q i = .get n).ι => j.2
    poly [of_get]

end QL
