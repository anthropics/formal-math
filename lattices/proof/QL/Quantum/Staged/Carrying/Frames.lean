/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Gates
import QL.Quantum.Staged.Carrying.Carries
import QL.Quantum.Stream.Rules.Moves
public import QL.Quantum.Staged.Carrying.Long

/-! # Staged circuits beside other registers, under a control, in a row; short circuits on one cell -/

public section

namespace QL

open QL.BinaryTree Ins Staged

section Sigma

variable {C : Type} [Enc C] {A : C → Type} {α : ∀ c, Lay (A c)} {w g : ℕ}

/-- The first cell holds the encoding of `c`, of which `γ` puts more on the trash; then a block that depends on `c`. -/
@[expose] def Lay.above (γ : Lay C) (w g : ℕ) (α : ∀ c, Lay (A c)) : Lay (Σ c, A c) :=
  (γ.prod (.sigma w g α)).comap fun x => (x.1, x)

/-- The content of the first cell is fetched. -/
private theorem Lay.fetch_above {γ : Lay C} {g₀} (hγ : γ.w = 0 ∧ γ.g = g₀) {x} (hα : (α x.1).w ≤ w ∧ (α x.1).g = g)
    (u v : BinaryTree) : (γ.above w g α).seat (tapes [u]) x ∘ Prod.map (Equiv.swap (.loc, 1) (.work, 0)) id =
      setLoc (tapes [u, enc x.1]) (Function.extend (Site.shift 2 (1 + ·) g₀) ((α _).seat (tapes [v]) x.2)
        (γ.seat (tapes [u, enc x.1]) x.1)) ∧ setLoc (tapes [u, enc x.1, v]) (Function.extend (Site.shift 2 (1 + ·) g₀)
        ((α _).seat (tapes [v]) x.2) (γ.seat (tapes [u, enc x.1]) x.1)) = Function.extend (Site.shift 2 (1 + ·) g₀)
        ((α _).seat (tapes [v]) x.2) (γ.seat (tapes [u, enc x.1]) x.1) := by
  rw [Site.extend_shift (add_right_injective 1) (z := setLoc (tapes [u, enc x.1, v])
    ((γ.above w g α).seat (tapes [u]) x ∘ Prod.map (Equiv.swap (.loc, 1) (.work, 0)) id))]
  · constructor <;> funext ⟨⟨z, n⟩, i⟩ <;> cases z <;> try rfl
    rcases n with _ | _ | n <;> simp [Equiv.swap_apply_def, setLoc, seat, above, prod, sigma, hγ] <;> rfl
  · rintro ⟨⟨_ | _ | _, n⟩, i⟩ <;> simp [Cell.shift, Equiv.swap_apply_def, setLoc, seat, above, prod, sigma, hγ, hα,
      Nat.add_comm 1] <;> first | rfl | (split <;> simp [*]; omega)
  · rintro (_ | _ | _) h i <;> first | rfl | omega
  · intro n off i
    obtain rfl : n = 0 := by_contra fun pos => off ⟨n - 1, by dsimp only; omega⟩
    exact (congrFun code_nil i).trans (by simp [seat, hγ])
  · intro n low i
    simp [Equiv.swap_apply_def, setLoc, seat, above, prod, hγ, low, low.trans_le (Nat.le_add_right ..)]

theorem Lay.above_void : Lay.above ⟨0, 0, fun _ _ _ => false, fun _ _ _ => false⟩ w g α = .sigma w g α := by
  simp [above, comap, prod, sigma]

theorem Lay.InjOn.above {γ : Lay C} {R : C → Prop} {P : ∀ c, A c → Prop} (hγ : γ.w = 0) (hC : (Lay.mark id γ).InjOn R)
    (inj : ∀ c, R c → (α c).InjOn (P c) ∧ (α c).w ≤ w ∧ (α c).g = g) :
    (γ.above w g α).InjOn fun x => R x.1 ∧ P x.1 x.2 := by
  rintro ⟨⟨c, a⟩, o⟩ ⟨⟨c', a'⟩, o'⟩ work trash
  simp only [Lay.above, Lay.comap, Lay.prod, Lay.sigma, hγ, Nat.not_lt_zero, ite_false, Nat.sub_zero] at work trash
  cases hC ⟨c, o.1⟩ ⟨c', o'.1⟩ (fun k hk => by
      obtain rfl : k = 0 := by simpa [Lay.mark, Lay.comap, Lay.prod, Lay.cell, hγ] using hk
      exact work 0 (by omega))
    fun k hk => by
      replace hk : k < γ.g := by simpa [Lay.mark, Lay.comap, Lay.prod, Lay.cell] using hk
      simpa [Lay.mark, Lay.comap, Lay.prod, Lay.cell, hk] using trash k (by omega)
  obtain ⟨inj, le, eq⟩ := inj c o.1
  cases inj ⟨a, o.2⟩ ⟨a', o'.2⟩ (fun k (hk : k < (α c).w) => by simpa [Lay.comap, hk] using work (k + 1) (by omega))
    fun k (hk : k < (α c).g) => by simpa [Lay.comap] using trash (γ.g + k) (by omega)
  rfl

end Sigma

private theorem Lay.InjOn.pair {K A : Type} {δ : Lay (K × A)} {R : K → Prop} {P : A → Prop}
    (h : δ.InjOn fun x => R x.1 ∧ P x.2) : (δ.comap fun x : Σ _ : K, A => (x.1, x.2)).InjOn fun x => R x.1 ∧ P x.2 := by
  rintro ⟨⟨c, a⟩, o⟩ ⟨⟨c', a'⟩, o'⟩ e e'
  cases h ⟨(c, a), o⟩ ⟨(c', a'), o'⟩ e e'
  rfl

/-- Two tapes further up, the second tape is not written. -/
private theorem not_writes_lift {l : List Ins} {o g w} (tape : w.1 = (.loc, 1)) :
    ∀ p ∈ trace (l.map (lift 2 o)) g, ¬p.Writes w := by
  induction l generalizing g with
  | nil => nofun
  | cons i l ih =>
    refine List.forall_mem_cons.2 ⟨?_, ih⟩
    rcases i with C | ⟨_ | _, _⟩ | _ | _ <;> simp [onto, Ins.op, Op.Writes, cell, tape, Circ.on, Gate.targets_map]
    rintro _ - _ - rfl
    simp [Wire.loc, Wire.tapes] at tape

variable [Extra] [so : Sockets]

namespace Carries

variable {rev : Prop} {l : List Ins} {e e' o : ℕ} {S : ℕ∞} {X : Type} {inp : X → BinaryTree} {A B K : X → Type}
  {α : ∀ k, Lay (A k)} {β : ∀ k, Lay (B k)} {γ : ∀ k, Lay (K k)} {P : ∀ k, A k → Prop} {P' : ∀ k, B k → Prop}
  {R : ∀ k, K k → Prop} {C : ∀ k, Staged (A k) (B k)}

/-- A further register lies to the right; it may lie below on the trash if the circuit keeps nothing there. -/
theorem first {g₀ : ℕ} (H : Carries rev l e S inp fun k => ⟨α k, P k, β k, P' k, C k⟩) (inj : ∀ k, (γ k).InjOn (R k))
    (hγ : ∀ k, (γ k).g = g₀ ∧ e + (γ k).w ≤ e' ∧ ((α k).w = e ∧ (β k).w = e ∨ (γ k).w = 0))
    (below : g₀ = 0 ∨ ∀ k, (α k).g = 0 ∧ (β k).g = 0 := by exact .inl rfl) :
    Carries rev l e' S inp fun k => ⟨(α k).prod (γ k), fun x => P k x.1 ∧ R k x.2, (β k).prod (γ k),
      fun x => P' k x.1 ∧ R k x.2, onFst fun _ => C k⟩ := by
  have same k : l.map (onto 0 (makeRoom e (e' - e))) = l := (H.box k).keeps.map_onto fun _ h => ite_eq_left h
  have box k : LBox l e' S ((α k).prod (γ k)).w ((α k).prod (γ k)).g ((β k).prod (γ k)).w ((β k).prod (γ k)).g := by
    have := hγ k
    have := (H.box k).src
    have := (H.box k).tgt
    simp only [Lay.prod, (hγ k).1, Nat.add_comm _ g₀] at *
    exact same k ▸ (H.box k).onto 0 g₀ (fun c hc => by simp only [makeRoom, hc, ite_true]; omega) (by omega) (by omega)
  have src k := (H.src k).prod (inj k)
  have tgt k := (H.tgt k).prod (inj k)
  have turned {A : X → Type} {α : ∀ k, Lay (A k)} {P : ∀ k, A k → Prop}
      (inj : ∀ k, ((α k).prod (γ k)).InjOn fun x => P k x.1 ∧ R k x.2) k :
      (((α k).prod (γ k)).comap fun x : Σ _ : K k, A k => (x.2, x.1)).InjOn fun x => P k x.2 ∧ R k x.1 := by
    rintro ⟨⟨c, a⟩, o⟩ ⟨⟨c', a'⟩, o'⟩ e e'
    cases inj k ⟨(a, c), o⟩ ⟨(a', c'), o'⟩ e e'
    rfl
  suffices main : Carries rev l e' S inp fun k => ⟨((α k).prod (γ k)).comap fun x : Σ _ : K k, A k => (x.2, x.1),
      fun x => P k x.2 ∧ R k x.1, ((β k).prod (γ k)).comap fun x : Σ _ : K k, B k => (x.2, x.1),
      fun x => P' k x.2 ∧ R k x.1, .ctl fun _ => C k⟩ by
    have split := recast (rev := rev) (S := S) (inp := inp) (f := fun k (x : A k × K k) => (⟨x.2, x.1⟩ : Σ _, _))
      (.inl rfl) (fun k => ⟨(box k).src, (box k).src⟩) (fun _ => ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩) src main.src
      (fun _ _ => id) fun _ _ x o => ⟨(x.2, x.1), o, fun _ => ⟨by rintro rfl; rfl, by rintro rfl; rfl⟩⟩
    have join := recast (rev := rev) (S := S) (inp := inp) (f := fun k (x : Σ _ : K k, B k) => (x.2, x.1))
      (.inl rfl) (fun k => ⟨(box k).tgt, (box k).tgt⟩) (fun _ => (Lay.Agree.comap ..).on _) main.tgt tgt
      (fun _ _ => id) fun _ _ x o => ⟨⟨x.2, x.1⟩, o, fun _ => ⟨by rintro rfl; rfl, by rintro rfl; rfl⟩⟩
    have all := split.seq (main.seq join)
    rwa [List.append_nil] at all
  refine intro box (turned src) (turned tgt) fun φ y₀ hg _ => ?_
  obtain ⟨m, M, moved⟩ := (H.box (φ y₀)).keeps.moved (makeRoom_injective e (e' - e)) 0 g₀
  have level y : (α (φ y)).g = (α (φ y₀)).g := by simpa [Lay.prod, Lay.comap, hγ] using hg y
  have seated {A : X → Type} (α : ∀ k, Lay (A k)) (P) (hα : ∀ k, (α k).w ≤ e ∧ ((α k).w = e ∨ (γ k).w = 0) ∧
      (g₀ = 0 ∨ (α k).g = 0)) k (c : {c // R k c}) a :
      Lay.seats (fun k => ((α k).prod (γ k)).comap fun x : Σ _ : K k, A k => (x.2, x.1))
        (fun k x => P k x.2 ∧ R k x.1) ([inp ·]) k ⟨c, a⟩ = (Lay.seats α P ([inp ·]) k a).map
            (Function.extend (Site.shift 0 (makeRoom e (e' - e)) g₀) ·
          (((γ k).beyond e).seat (tapes [inp k]) c)) := by
    have := hγ k
    by_cases o : P k a <;> simp only [Lay.seated, c.2, o, and_true, ite_true, ite_false,
        Option.map_some, Option.map_none, ← (hγ k).1,
      Lay.seat_comap, Lay.seat_left (hα k).1 (show (γ k).w ≤ e' - e by omega) (hα k).2.1 ((hγ k).1 ▸ (hα k).2.2)]
  rw [same (φ y₀)] at moved
  change Op.ops.Enacts _ (trace _ ((α (φ y₀)).g + (γ (φ y₀)).g)) _ _ _ _
  rw [(hγ _).1, add_comm, moved]
  refine (H.run (fun p : Σ y, {c // R (φ y) c} => φ p.1) _ fun p => level p.1).amid M
    (fun y c => ((γ (φ y)).beyond e).seat (tapes [inp (φ y)]) c) (fun _ _ e _ => e)
    (fun y c c' _ off => inj _ c c' (fun n hn => funext fun i => ?_) fun n hn => funext fun i => ?_)
    (fun y => seated α P (fun k => ⟨(H.box k).src, (hγ k).2.2.imp_left And.left, below.imp_right (· k |>.1)⟩) (φ y))
    (fun y => seated β P' (fun k => ⟨(H.box k).tgt, (hγ k).2.2.imp_left And.right, below.imp_right (· k |>.2)⟩) (φ y))
    ?_ ?_
  · have := hγ (φ y)
    replace hn : n < (γ (φ y)).w := hn
    simpa [Lay.seat, Lay.beyond, Lay.comap, hn] using off ((.work, e + n), i)
      (Site.not_mem_range_shift.2 (by simp [makeRoom]; grind))
  · replace hn : n < (γ (φ y)).g := hn
    simpa [Lay.seat, Lay.beyond, Lay.comap, hn] using off ((.trash, n), i)
      (Site.not_mem_range_shift.2 (by simpa [hγ] using hn))
  all_goals exact fun _ _ _ h => ite_eq_right fun o => h o.2

/-- A further register lies to the left, and below on the trash; it is written as a control. -/
theorem beside {g₀ : ℕ} (H : Carries rev l e S inp fun k => ⟨α k, P k, β k, P' k, C k⟩) (inj : ∀ k, (γ k).InjOn (R k))
    (hγ : ∀ k, (γ k).w = o ∧ (γ k).g = g₀) :
    Carries rev (l.map (lift 0 o)) (o + e) S inp fun k =>
      ⟨((γ k).prod (α k)).comap fun x : Σ _ : K k, A k => (x.1, x.2), fun x => R k x.1 ∧ P k x.2,
        ((γ k).prod (β k)).comap fun x : Σ _ : K k, B k => (x.1, x.2), fun x => R k x.1 ∧ P' k x.2,
        .ctl fun _ => C k⟩ := by
  refine intro (fun k => (hγ k).1 ▸ (H.box k).onto 0 _ (fun _ => (Nat.add_lt_add_left · _))
    (Nat.add_le_add_left (H.box k).src _) (Nat.add_le_add_left (H.box k).tgt _))
    (fun k => ((inj k).prod (H.src k)).pair) (fun k => ((inj k).prod (H.tgt k)).pair) fun φ y₀ hg _ => ?_
  obtain ⟨m, M, moved⟩ := (H.box (φ y₀)).keeps.moved (add_right_injective o) 0 g₀
  have level y : (α (φ y)).g = (α (φ y₀)).g := by simpa [Lay.prod, Lay.comap, hγ] using hg y
  have seated {A : X → Type} (α : ∀ k, Lay (A k)) (P) k (c : {c // R k c}) a :
      Lay.seats (fun k => ((γ k).prod (α k)).comap fun x : Σ _ : K k, A k => (x.1, x.2))
        (fun k x => R k x.1 ∧ P k x.2) ([inp ·]) k ⟨c, a⟩ = (Lay.seats α P ([inp ·]) k a).map
          (Function.extend (Site.shift 0 (o + ·) g₀) · ((γ k).seat (tapes [inp k]) c)) := by
    by_cases o : P k a <;> simp only [Lay.seated, c.2, o, true_and, ite_true, ite_false,
        Option.map_some, Option.map_none, ← (hγ k).1, ← (hγ k).2, Lay.seat_right,
      Lay.seat_comap]
  change Op.ops.Enacts _ (trace _ ((γ (φ y₀)).g + (α (φ y₀)).g)) _ _ _ _
  rw [(hγ _).2, moved]
  refine (H.run (fun p : Σ y, {c // R (φ y) c} => φ p.1) _ fun p => level p.1).amid M
    (fun y c => (γ (φ y)).seat (tapes [inp (φ y)]) c) (fun _ _ e _ => e)
    (fun y c c' _ off => inj _ c c' (fun n hn => funext fun i => ?_) fun n hn => funext fun i => ?_)
    (fun y => seated α P (φ y)) (fun y => seated β P' (φ y)) ?_ ?_
  · replace hn : n < (γ (φ y)).w := hn
    simpa [Lay.seat, Lay.comap, hn] using off ((.work, n), i)
      (Site.not_mem_range_shift.2 (by have := hγ (φ y); simp; omega))
  · replace hn : n < (γ (φ y)).g := hn
    simpa [Lay.seat, Lay.comap, hn] using off ((.trash, n), i) (Site.not_mem_range_shift.2 (by simpa [hγ] using hn))
  all_goals exact fun _ _ _ h => ite_eq_right fun o => h o.1

/-- `beside` for a pair of registers. -/
theorem second {g₀ : ℕ} (H : Carries rev l e S inp fun k => ⟨α k, P k, β k, P' k, C k⟩) (inj : ∀ k, (γ k).InjOn (R k))
    (hγ : ∀ k, (γ k).w = o ∧ (γ k).g = g₀) :
    Carries rev (l.map (lift 0 o)) (o + e) S inp fun k => ⟨(γ k).prod (α k),
      fun x => R k x.1 ∧ P k x.2, (γ k).prod (β k), fun x => R k x.1 ∧ P' k x.2, onSnd fun _ => C k⟩ := by
  have main := H.beside inj hγ
  have split := recast (rev := rev) (S := S) (inp := inp) (f := fun k (x : K k × A k) => (⟨x.1, x.2⟩ : Σ _, _))
    (.inl rfl) (fun k => ⟨(main.box k).src, (main.box k).src⟩) (fun _ => ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    (fun k => (inj k).prod (H.src k)) main.src (fun _ _ => id)
    fun _ _ x o => ⟨(x.1, x.2), o, fun _ => ⟨by rintro rfl; rfl, by rintro rfl; rfl⟩⟩
  have join := recast (rev := rev) (S := S) (inp := inp) (f := fun k (x : Σ _ : K k, B k) => (x.1, x.2))
    (.inl rfl) (fun k => ⟨(main.box k).tgt, (main.box k).tgt⟩) (fun _ => (Lay.Agree.comap ..).on _) main.tgt
    (fun k => (inj k).prod (H.tgt k)) (fun _ _ => id)
    fun _ _ x o => ⟨⟨x.1, x.2⟩, o, fun _ => ⟨by rintro rfl; rfl, by rintro rfl; rfl⟩⟩
  have all := split.seq (main.seq join)
  rwa [List.append_nil] at all

/-- The circuit is controlled by a register `K k`, which lies on the trash; a part of the input is the content of the
first cell. -/
theorem ctlOn [∀ k, Enc (K k)] {A B : ∀ k, K k → Type} {α : ∀ k c, Lay (A k c)} {β : ∀ k c, Lay (B k c)}
    {P : ∀ k c, A k c → Prop} {P' : ∀ k c, B k c → Prop} {C : ∀ k c, Staged (A k c) (B k c)} {w w' g₁ g₂ : X → ℕ}
    {g₀ : ℕ} (H : Carries rev l e S (fun c : Σ k, {c // R k c} => inp c.1 ⫶ enc c.2.1)
      fun c => ⟨α c.1 c.2, P c.1 c.2, β c.1 c.2, P' c.1 c.2, C c.1 c.2⟩)
    (ne : ∀ k, ∃ c, R k c) (hγ : ∀ k, (γ k).w = 0 ∧ (γ k).g = g₀) (inj : ∀ k, (Lay.mark id (γ k)).InjOn (R k))
    (hα : ∀ k c, R k c → (α k c).w ≤ w k ∧ (α k c).g = g₁ k) (hβ : ∀ k c, R k c → (β k c).w ≤ w' k ∧ (β k c).g = g₂ k)
    (le : ∀ k, w k ≤ e ∧ w' k ≤ e) {D : Circ Wire} (wf : D.WF) (hD : ∀ k c, R k c →
      D.act (.ket (lay (tapes [inp k, enc c]))) = .ket (lay (tapes [inp k, enc c, inp k ⫶ enc c]))) :
    Carries rev ([swap (some 0) 1, gates D] ++ (l.map (lift 2 1) ++ [gates D.adj, swap (some 0) 1])) (e + 1) S inp
      fun k => ⟨(γ k).above (w k) (g₁ k) (α k), fun x => R k x.1 ∧ P k x.1 x.2, (γ k).above (w' k) (g₂ k) (β k),
        fun x => R k x.1 ∧ P' k x.1 x.2, .ctl (C k)⟩ := by
  classical
  have src k := Lay.InjOn.above (hγ k).1 (inj k) fun c o => ⟨H.src ⟨k, c, o⟩, hα k c o⟩
  have tgt k := Lay.InjOn.above (hγ k).1 (inj k) fun c o => ⟨H.tgt ⟨k, c, o⟩, hβ k c o⟩
  have fetch {w g} (le : w ≤ e + 1) : LBox [swap (some 0) 1, gates D] (e + 1) S w g w g :=
    .still (by simpa [Inside] using wf.ok) le le
  have restore {w g} (le : w ≤ e + 1) : LBox [gates D.adj, swap (some 0) 1] (e + 1) S w g w g :=
    .still (by simpa [Inside] using wf.adj.ok) le le
  have wide k {m} (hm : m ≤ e) : (γ k).w + (m + 1) ≤ e + 1 := by rw [(hγ k).1]; omega
  refine intro (fun k => (ne k).elim fun c o => (fetch (wide k (le k).1)).append (.append ((hα k c o).2 ▸ (hβ k c o).2 ▸
    (H.box ⟨k, c, o⟩).onto 2 _ (fun _ => by omega) (wide k (le k).1) (wide k (le k).2)) (restore (wide k (le k).2))))
    src tgt fun {Y} φ y₀ hg _ => ?_
  obtain ⟨c₀, o₀⟩ := ne (φ y₀)
  obtain ⟨m, M, moved⟩ := (H.box ⟨_, c₀, o₀⟩).keeps.moved (add_right_injective 1) 2 g₀
  -- the content of the first cell lies on the second tape
  let out k (c : K k) := (γ k).seat (tapes [inp k, enc c]) c
  let mid {A : ∀ k, K k → Type} (α : ∀ k c, Lay (A k c)) (P : ∀ k c, A k c → Prop) :
      Seats (Site → Bool) fun y => Σ c, A (φ y) c := fun y x => if R _ x.1 ∧ P _ _ x.2 then some (Function.extend
        (Site.shift 2 (1 + ·) g₀) ((α _ _).seat (tapes [inp (φ y) ⫶ enc x.1]) x.2) (out _ x.1)) else none
  have moves {A α P} {w g : X → ℕ} (size : ∀ k c, R k c → (α k c).w ≤ w k ∧ (α k c).g = g k) y x h
      (o : R _ x.1 ∧ P _ _ x.2) :
      ∃ z, mid (A := A) α P y x = some z ∧
        Ins.run [swap (some 0) 1, gates D] h (.ket (((γ _).above (w (φ y)) (g (φ y)) (α _)).seat
            (tapes [inp (φ y)]) x)) =
          .ket z ∧ Ins.run [gates D.adj, swap (some 0) 1] h (.ket z) =
          .ket (((γ _).above (w (φ y)) (g (φ y)) (α _)).seat (tapes [inp (φ y)]) x) := by
    have forth : Ins.run [swap (some 0) 1, gates D] h (.ket (((γ _).above (w (φ y)) (g (φ y)) (α _)).seat
        (tapes [inp (φ y)]) x)) = .ket (Function.extend (Site.shift 2 (1 + ·) g₀)
          ((α _ _).seat (tapes [inp (φ y) ⫶ enc x.1]) x.2) (out _ x.1)) := by
      have := Lay.fetch_above (hγ _) (size _ _ o.1) (inp (φ y)) (inp (φ y) ⫶ enc x.1)
      exact (run_swap_ket ..).trans (this.1 ▸ (Circ.act_setLoc (hD _ _ o.1) _).trans (congrArg _ this.2))
    exact ⟨_, ite_eq_left o, forth, forth ▸ (fetch (w := 0) (Nat.zero_le _)).keeps.run_adj_run _⟩
  have apart {A α P} {w g : X → ℕ} (size : ∀ k c, R k c → (α k c).w ≤ w k ∧ (α k c).g = g k)
      (inj : ∀ k, ((γ k).above (w k) (g k) (α k)).InjOn fun x => R k x.1 ∧ P k x.1 x.2) :
      (mid (A := A) α P).Apart fun y => inp (φ y) := by
    have back {y x z} (hz : mid α P y x = some z) : ∃ u, Lay.seats (fun y => (γ _).above (w (φ y)) (g (φ y)) (α _))
        (fun _ x => R _ x.1 ∧ P _ _ x.2) (fun y => [inp (φ y)]) y x = some u ∧
          Ins.run [gates D.adj, swap (some 0) 1] 0 (.ket z) = .ket u := by
      have o := (Option.ite_none_right_eq_some.1 hz).1
      obtain ⟨_, same, -, run⟩ := moves size y x 0 o
      exact ⟨_, Lay.mem_seats.2 ⟨o, rfl⟩, Option.some.inj (same.symm.trans hz) ▸ run⟩
    refine ⟨fun _ _ _ _ _ h h' => ?_, fun _ _ _ _ h h' => ?_⟩ <;> obtain ⟨u, hu, e⟩ := back h <;>
      obtain ⟨u', hu', e'⟩ := back h' <;> obtain rfl : u = u' := Amp.ket_injective (e.symm.trans e')
    exacts [(Lay.apart fun y => inj (φ y)).key _ _ _ _ _ hu hu', (Lay.apart fun y => inj (φ y)).state _ _ _ _ hu hu']
  have level (p : Σ y, {c // R (φ y) c}) : (α _ p.2.1).g = (α _ c₀).g := by
    simpa [Lay.above, Lay.prod, Lay.comap, Lay.sigma, hγ, (hα _ _ p.2.2).2, (hα _ _ o₀).2] using hg p.1
  rw [trace_append, trace_append, show last [swap (some 0) 1, gates D] ((γ (φ y₀)).above _ _ _).g = g₀ + (α _ c₀).g from
    congrArg₂ _ (hγ _).2 (hα _ _ o₀).2.symm, moved]
  refine .around ((H.run (fun p : Σ y, {c // R (φ y) c} => ⟨φ p.1, p.2⟩) _ level).amid M (fun y => out (φ y))
      (fun _ _ e _ => (cons.inj e).1) (fun y c c' e off => inj _ c c' (fun n hn => ?_) fun n hn => funext fun i => ?_)
      (fun _ c _ => ?_) (fun _ c _ => ?_) ?_ ?_)
    ((fetch (w := 0) (Nat.zero_le _)).keeps.takes (by simp) (Lay.apart fun _ => src _) (apart hα src)
      (fun y x _ hz => ?_) fun _ y x hx => ⟨x, by simpa [mid] using hx, fun _ => .rfl⟩)
    ((restore (w := 0) (Nat.zero_le _)).keeps.takes (by simp) (apart hβ tgt) (Lay.apart fun _ => tgt _)
      (fun y x _ hz => ?_) fun _ y x hx => ⟨x, by simpa [mid] using hx, fun _ => .rfl⟩)
  · obtain rfl : n = 0 := by simpa [Lay.mark, Lay.comap, Lay.prod, Lay.cell, hγ] using hn
    exact congrArg Lay.code (cons.inj e).2
  · replace hn : n < (γ (φ y)).g := by simpa [Lay.mark, Lay.comap, Lay.prod, Lay.cell] using hn
    simpa [out, Lay.seat, Lay.mark, Lay.comap, Lay.prod, Lay.cell, hn] using off ((.trash, n), i)
      (Site.not_mem_range_shift.2 (by simpa [hγ] using hn))
  iterate 2 simp only [mid, Lay.seated, c.2, true_and, apply_ite (Option.map _), Option.map_some, Option.map_none]
  iterate 2 exact fun _ _ _ h => ite_eq_right fun o => h o.1
  · obtain ⟨o, rfl⟩ := Lay.mem_seats.1 hz
    exact (moves hα y x _ o).imp fun _ h => ⟨h.1, h.2.1⟩
  have o := (Option.ite_none_right_eq_some.1 hz).1
  obtain ⟨_, same, -, run⟩ := moves hβ y x _ o
  exact ⟨_, Lay.mem_seats.2 ⟨o, rfl⟩, Option.some.inj (same.symm.trans hz) ▸ run⟩

/-- The value `v k` is written on a local tape, and the input is extended by it. -/
theorem given [∀ k, Enc (K k)] {v : ∀ k, K k} {C : ∀ k, K k → Staged (A k) (B k)} {D : Circ Wire}
    (H : Carries rev l e S (fun k => inp k ⫶ enc (v k)) fun k => ⟨α k, P k, β k, P' k, C k (v k)⟩) (wf : D.WF)
    (hD : ∀ k, D.act (.ket (lay (tapes [inp k]))) = .ket (lay (tapes [inp k, enc (v k), inp k ⫶ enc (v k)]))) :
    Carries rev (gates D :: (l.map (lift 2 0) ++ [gates D.adj])) e S inp
      fun k => ⟨α k, P k, β k, P' k, .given (v k) (C k)⟩ := by
  classical
  refine intro (H.wrap wf hD).box H.src H.tgt fun {Y} φ y₀ hg _ X' Γ ψ τ inj => ?_
  let T y := [enc (v (φ y)), inp (φ y) ⫶ enc (v (φ y))]
  let M {A : X → Type} (α : ∀ k, Lay (A k)) (P : ∀ k, A k → Prop) := Lay.seats
    (fun y => (α (φ y)).comap (Prod.snd (α := K (φ y)))) (fun y x => x.1 = v (φ y) ∧ P _ x.2) fun y => inp (φ y) :: T y
  have apart {A α P} (inj : ∀ k, (α k).InjOn (P k)) : (M (A := A) α P).Apart fun y => inp (φ y) :=
    Lay.apart fun k x x' e e' => Subtype.ext (Prod.ext (x.2.1.trans x'.2.1.symm)
      (Subtype.mk.inj (inj _ ⟨_, x.2.2⟩ ⟨_, x'.2.2⟩ e e')))
  have write {A α P} (inj : ∀ k, (α k).InjOn (P k)) g :
      Op.ops.Enacts True (trace [gates D] g) (fun y => inp (φ y)) (fun y => .map (v (φ y), ·))
        (Lay.seats (fun y => α (φ y)) (fun y => P (φ y)) fun y => [inp (φ y)]) (M (A := A) α P) := by
    refine .map (Keeps.takes (e := 0) (l := [gates D]) ⟨wf.ok, trivial⟩ (by simp) (Lay.apart fun _ => inj _) (apart inj)
      (fun k b u hu => ?_) fun _ k ⟨c, b⟩ hb => ?_)
    · obtain ⟨o, rfl⟩ := Lay.mem_seats.1 hu
      exact ⟨_, Lay.mem_seats.2 ⟨⟨rfl, o⟩, rfl⟩, Lay.act_seat (hD _) b⟩
    · obtain ⟨rfl, o⟩ : c = v (φ k) ∧ P _ b := by simpa [M] using hb
      exact ⟨b, Lay.isSome_seats.2 o, by simp⟩
  have before := (apart H.src).inj inj
  have after := (apart H.tgt).inj inj
  have reads {A α P} : Op.ops.Reads (·.1 = (.loc, 1)) (fun x => enc x.2.1) ((M (A := A) α P).places ψ τ) := by
    refine ⟨fun i => some ((.loc, 1), i), none,
      ⟨⟨by rintro i _ ⟨⟩; nofun, Lined.straight_of fun _ => ⟨rfl, rfl⟩⟩, nofun⟩, by rintro i i' _ ⟨⟩ ⟨⟩; rfl,
      by rintro _ _ ⟨⟩; rfl, fun x u hu => ?_⟩
    obtain ⟨_, hy, rfl⟩ := Option.map_eq_some_iff.1 hu
    obtain ⟨⟨eq, -⟩, rfl⟩ := Lay.mem_seats.1 hy
    exact fun i _ => by dsimp only; rw [eq]; rfl
  have shown {A α P} (apart : Apart ((M (A := A) α P).places ψ τ)) : Compiles (Op.ops.hardware Γ rev) []
      (fun k => .holds fun x => enc x.1) ((M α P).places ψ τ) ((M α P).places ψ τ) :=
    have ⟨r, way, row, once, _, read⟩ := reads
    .holds ⟨rfl, apart, r, way, row, once, read⟩
  have spared {A α P g} : (Op.ops.hardware Γ rev).guards (trace (l.map (lift 2 0)) g) (fun x => enc x.2.1)
      ((M (A := A) α P).places ψ τ) := by
    rintro _ ⟨⟩
    exact reads.comap (fun w tape => not_writes_lift tape) fun a y hy => ⟨a, y, hy, rfl, rfl⟩
  have inner (x : Σ k, K (φ (ψ k))) (hx : x ∉ Set.range fun k => ⟨k, v (φ (ψ k))⟩) : x.2 ≠ v (φ (ψ x.1)) :=
    fun e => hx ⟨x.1, Sigma.ext rfl (heq_of_eq e.symm)⟩
  have written g := (write H.src g _ _ ψ τ inj).forget (rev := rev) fun _ => trivial
  have erased g := ((write H.tgt g).adj Op.run_adj_adj _ _ ψ τ inj).forget (rev := rev) fun _ => trivial
  simp only [Keeps.adj_trace (e := 0) (l := [gates D]) ⟨wf.ok, trivial⟩] at erased
  rw [← List.singleton_append, trace_append, trace_append]
  refine (written _).seq ((shown before).seq (.seq (.controlled (.occurring (fun k => ⟨k, v (φ (ψ k))⟩)
    (fun _ _ e => congrArg Sigma.fst e) ?_ ?_ ?_) before after spared spared) ((shown after).seq (erased _))))
  · convert H.up φ y₀ hg (fun y => inp (φ y)) (fun y => enc (v (φ y))) _ _ ψ τ inj using 2 <;>
      simp [M, T, Seats.places, Lay.seated]
  all_goals exact fun x hx => by simp [M, Seats.places, Lay.seated, inner _ hx]

/-- `n` blocks side by side. -/
theorem each {n r : ℕ} {l : Fin n → List Ins} {C : ∀ k, Fin n → Staged (A k) (B k)}
    (H : ∀ i, Carries rev (l i) e S inp fun k => ⟨α k, P k, β k, P' k, C k i⟩) {g : ℕ}
    (hα : ∀ k, (α k).g = 0 ∧ ((α k).w = o ∧ e = o ∨ (α k).w = 0)) (hβ : ∀ k, (β k).w = o ∧ (β k).g = g) (he : e ≤ o + r)
    (src : ∀ k, (α k).InjOn (P k)) (tgt : ∀ k, (β k).InjOn (P' k)) :
    Carries rev (stagger o (List.ofFn l)) (n * o + r) S inp fun k => ⟨(α k).pi n, fun x => ∀ i, P k (x i), (β k).pi n,
      fun x => ∀ i, P' k (x i), .each n (C k)⟩ := by
  induction n with
  | zero =>
    exact recast (.inl rfl) (by simp [Lay.pi]) (fun _ => ⟨by simp [Lay.pi, Lay.comap], by simp [Lay.pi, Lay.comap],
      by simp [Lay.pi, Lay.comap]⟩) (fun _ => (src _).pi 0) (fun _ => (tgt _).pi 0) (fun _ _ _ => nofun)
      fun _ _ _ _ => ⟨nofun, nofun, fun _ => iff_of_true (Subsingleton.elim ..) (Subsingleton.elim ..)⟩
  | succ n ih =>
    have wα k : (α k).w ≤ o := by have := hα k; omega
    have one := (H 0).first (g₀ := 0) (e' := (n + 1) * o + r) (fun k => (src k).pi n) fun k => by
      obtain ⟨g, ⟨w, rfl⟩ | w⟩ := hα k <;> simp [Lay.pi, Nat.succ_mul, g, w, hβ] <;> omega
    have rest := ((ih fun i => H i.succ).second tgt hβ).widen (e' := (n + 1) * o + r) fun _ => by
      rw [Nat.succ_mul]; omega
    have split := recast (rev := rev) (S := S) (inp := inp) (e := (n + 1) * o + r)
      (α := fun k => (α k).pi (n + 1)) (f := fun k x => (x 0, Fin.tail x)) (.inl rfl)
      (fun k => ⟨?_, (one.box k).src⟩) (fun _ => (Lay.agree_pi_succ n).on _) (fun k => (src k).pi _) one.src
      (fun _ _ h => ⟨h 0, fun _ => h _⟩) fun _ _ b h => ⟨Fin.cons b.1 b.2, Fin.forall_fin_succ.2 h, fun _ =>
        ⟨by rintro rfl; simp, by rintro rfl; simp⟩⟩
    have join := recast (rev := rev) (S := S) (inp := inp) (e := (n + 1) * o + r)
      (β := fun k => (β k).pi (n + 1)) (f := fun k x => Fin.cons x.1 x.2) (.inl rfl)
      (fun k => ⟨(rest.box k).tgt, by simp [Lay.pi, hβ]⟩)
      (fun _ => (Lay.Agree.symm (e := (Fin.consEquiv fun _ => _).symm) (Lay.agree_pi_succ n)).on _) rest.tgt
      (fun k => (tgt k).pi _)
      (fun _ x h => Fin.cases h.1 h.2) fun _ _ b h => ⟨(b 0, Fin.tail b), ⟨h 0, fun _ => h _⟩, fun _ =>
        ⟨by rintro rfl; simp, by rintro rfl; simp⟩⟩
    · rw [List.ofFn_succ]
      have all := split.seq ((one.seq rest).seq join)
      rwa [List.append_nil] at all
    · exact le_add_right (Nat.mul_le_mul_left _ (wα k))

end Carries

/-! ## Short circuits -/

section Small

variable {Γ X : Type} {rev : Prop} {A B : X → Type}

/-- The gates, one by one. -/
@[expose] def Ins.single (D : Circ Wire) : List Ins := D.map fun g => gates [g]

omit [Extra] [Sockets] in
@[simp] theorem Ins.last_single (D : Circ Wire) (x : ℕ) : last (single D) x = x := by
  induction D with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem Ins.keeps_single {D : Circ Wire} (wf : D.Ok) {e x} : Keeps e (single D) x := by
  induction D with
  | nil => trivial
  | cons _ _ ih => exact ⟨List.forall_mem_singleton.2 (wf _ (.head _)), ih fun g hg => wf g (.tail _ hg)⟩

omit [Extra] [Sockets] in
/-- The gates of a circuit follow one by one. -/
theorem Unfolds.single {Γ : Ctx} {Z : Γ.ι → Reach} {H N q : Γ.ι → ℕ} {l : Γ.ι → List Ins} {D : Γ.ι → Circ Wire}
    (h : Unfolds Γ Z H N q l) (hD : Wired Γ D) :
    Unfolds Γ Z H N (fun i => q i + 2 * (D i).length) fun i => l i ++ single (D i) := by
  obtain ⟨_, m, hP, hm, h⟩ := h
  obtain ⟨T, L, _, hT, hL, _, box⟩ := hD.box
  refine ⟨_, fun i => { m i with width := max (m i).width (L i), tapes := max (m i).tapes (T i) },
    hP.tm_seqs (hD.poly.list_map (f := fun _ g => .gates [g]) (Poly.var.cons .nil).tm_gates),
    { hm with width := hm.width.max hL, tapes := hm.tapes.max hT }, fun i => ?_⟩
  simp only [Ins.single, List.map_eq_flatMap (f := fun g => Ins.gates [g]), Tm.Within]
  refine (((h i).mono le_rfl le_rfl (by dsimp only; omega) le_rfl le_rfl (by dsimp only; omega) le_rfl).seqs
    fun g hg => .gates (n := 0) fun w hw =>
      ((box i).1 w (List.mem_flatMap_of_mem hg (by simpa [Circ.wires] using hw))).imp ?_ ?_).steps ?_
  exacts [by omega, by omega, by ring_nf; omega]

omit [Extra] [Sockets] in
theorem Ins.trace_single (D : Circ Wire) (x : ℕ) : trace (single D) x = D.map fun g => .gates [g.map Wire.loc] := by
  induction D <;> simp_all [Ins.single, Ins.trace, Ins.op, Circ.on]

omit [Sockets] in
/-- The gates of a short circuit are operations on the local tapes. -/
theorem Op.moved_loc {defers watch} :
    (Gate.ops Wire defers ⊥ watch).Moved (ops defers watch) (fun g => gates [g.map Wire.loc]) Wire.loc where
  inj := Wire.loc_injective
  rows r row := ⟨fun i _ hi => by
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.1 hi
      nofun, Lined.Straight.map row (.of fun _ _ _ h => ⟨congrArg (Zone.loc, ·) h.1, h.2⟩)⟩
  act g := Circ.act_on_push Wire.loc_injective [g]
  inv g := ⟨by cases g <;> rfl, by simp [ops]⟩
  plain _ _ := nofun
  observes := by rintro _ _ ⟨_, _ | _, -, -, ne, kept, -⟩; exacts [(ne rfl).elim, (kept _ (.head _)).elim]
  defers := id
  writes := by
    cases watch <;> rintro _ ⟨⟩
    exact ⟨_, rfl, fun γ w ⟨_, one, hit⟩ => (List.mem_map_of_injective Wire.loc_injective).1
      (γ.targets_map _ ▸ List.mem_singleton.1 one ▸ hit)⟩

omit [Extra] [Sockets] in
theorem Lay.injOn_cell {A : Type} [Enc A] {P : A → Prop} (h : ∀ a a', P a → P a' → enc a = enc a' → a = a') :
    (Lay.cell : Lay A).InjOn P := fun a a' e _ => Subtype.ext (h _ _ a.2 a'.2 (Lay.code_injective (e 0 one_pos)))

/-- A short circuit on one cell. -/
theorem Carries.small [∀ k, Enc (A k)] [∀ k, Enc (B k)] {inp : X → BinaryTree} {S : ℕ∞} {P : ∀ k, A k → Prop}
    {P' : ∀ k, B k → Prop} {C : ∀ k, Staged (A k) (B k)} {D : Circ Wire} (wf : D.Ok)
    (src : ∀ k, (Lay.cell : Lay (A k)).InjOn (P k)) (tgt : ∀ k, (Lay.cell : Lay (B k)).InjOn (P' k))
    (h : (Gate.ops Wire False).Enacts rev D inp C
      (fun k a => (Contents.when P (fun k a => tapes [inp k, enc a]) k a).map lay)
      fun k b => (Contents.when P' (fun k b => tapes [inp k, enc b]) k b).map lay) :
    Carries rev ([swap (some 0) 1] ++ (single D ++ [swap (some 0) 1])) 1 S inp fun k =>
        ⟨.cell, P k, .cell, P' k, C k⟩ := by
  classical
  refine ⟨fun _ => ⟨le_rfl, le_rfl, by simp [Inside, keeps_single wf], by simp [Lay.cell],
    .of_forall (by simp [Ins.single]; grind)⟩, src, tgt, fun φ g _ => ?_⟩
  let mid {A : X → Type} [∀ k, Enc (A k)] (P : ∀ k, A k → Prop) : Seats (Site → Bool) fun y => A (φ y) :=
    fun y a => if P _ a then some (Lay.unit.seat (tapes [inp (φ y), enc a]) ()) else none
  have apart {A : X → Type} [∀ k, Enc (A k)] {P : ∀ k, A k → Prop} (inj : ∀ k, (Lay.cell : Lay (A k)).InjOn (P k)) :
      (mid P).Apart fun y => inp (φ y) := by
    refine ⟨fun _ _ _ _ _ h h' => ?_, fun _ a a' _ h h' => ?_⟩ <;>
      obtain ⟨o, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h <;> obtain ⟨o', same⟩ := Option.ite_none_right_eq_some.1 h'
    · exact Lay.code_injective (funext fun i => congrFun (Option.some.inj same).symm ((.loc, 0), i))
    · exact congrArg Subtype.val (inj _ ⟨a, o⟩ ⟨a', o'⟩
        (fun _ _ => funext fun i => congrFun (Option.some.inj same).symm ((.loc, 1), i)) nofun)
  have sw {g} : Keeps 1 [swap (some 0) 1] g := by simp [Inside]
  rw [trace_append, trace_append, trace_single]
  refine .around (((h.comp φ).frame Op.moved_loc (fun _ => Lay.unit.seat (tapes []) ()) fun _ _ e _ => e).seats ?_ ?_)
    (sw.takes (by simp) (Lay.apart fun _ => src _) (apart src) (fun y a _ hz => ?_) fun _ _ b hb =>
      ⟨b, by simpa [mid] using hb, fun _ => .rfl⟩)
    (sw.takes (by simp) (apart tgt) (Lay.apart fun _ => tgt _) (fun y b _ hz => ?_) fun _ _ b hb =>
      ⟨b, by simpa [mid] using hb, fun _ => .rfl⟩)
  iterate 2
    exact fun y a => by simp [mid, Contents.when, apply_ite (Option.map _), ← setLoc_eq_extend]
  · obtain ⟨o, rfl⟩ := Lay.mem_seats.1 hz
    exact ⟨_, ite_eq_left o, (run_swap_one a).1⟩
  obtain ⟨o, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 hz
  exact ⟨_, Lay.mem_seats.2 ⟨o, rfl⟩, (run_swap_one b).2⟩

end Small

end QL
