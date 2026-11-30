/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Ask.Compose
public import QL.Run.Texts.Ask
public import QL.Run.Short.Coins
import QL.Run.Short.Tactic

/-! # Composition: the time of a text whose oracle is answered by texts -/

public section

namespace QL.Common

open Alg

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, HasCoins (S i)] {I I' γ : Γ.ι → Type}
  {O : ∀ i, I i → Type} {O' : ∀ i, I' i → Type} [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [∀ i, Enc (I' i)]
  [∀ i x, Enc (O' i x)] [∀ i, Enc (γ i)] {bd : ∀ i, I i → ℕ} {bd' : ∀ i, I' i → ℕ} {ans : ∀ i, AllowedAnswers (S i)}
  {n : Γ.ι → ℕ} {x : ∀ i, I i} {P : ∀ i, I i → Prop}

@[poly] theorem feas_toss {pace : Pace} (hn : PolyU Γ n) :
    Feas Γ (fun i => askAns (O := O i) (bd i)) fun i => toss (n i) :=
  Feas.inl (t := fun i => .ask (S := coinSig) (n i)) (.coin hn)

@[poly] theorem feas_query {pace : Pace} (hx : Poly Γ x) (hb : PBd Γ fun i => bd i (x i)) :
    Feas Γ (fun i => askAns (O := O i) (bd i)) fun i => query (x i) :=
  .ask ((PolyT.const _).cons hx) (.of_le (hb.add (.const 2)) fun
    | _, none, _ => Nat.le_add_left ..
    | _, some y, h => (Nat.add_comm ..).le.trans (Nat.add_le_add_right (h y rfl) 2))

@[poly] theorem poly_clip {o : ∀ i, Option (γ i)} (hn : PolyU Γ n) (ho : Poly Γ o) : Poly Γ fun i => clip (n i) (o i) :=
  (Poly.optionCases (b := fun _ => none) (f := fun i y => if leafCount y ≤ n i then some y else none) ho .none
    (.ite' (Poly.var.un_leafCount.toPoly.nat_le hn.toPoly.weaken) (.some .var) .none)).congr fun i => by
      cases o i <;> simp [clip, Option.filter]

/-- The size of what is read is at most the bound. -/
theorem poly_clip' {o : ∀ i, Option (γ i)} (hn : PolyU Γ n) (ho : Poly Γ o) : Poly Γ fun i => clip (n i) (o i) :=
  (poly_clip hn ho).resize_small (Small.of_le hn.bd fun _ _ => id).option fun _ _ e =>
    of_decide_eq_true (Option.filter_eq_some_iff.1 e).2

/-- Coins are tossed in polynomial time. -/
abbrev QuickCoins (Γ : Ctx) {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, HasCoins (S i)]
    (ans : ∀ i, AllowedAnswers (S i)) : Prop :=
  Feas (Γ.ext (fun _ => UnaryNumber) fun _ _ => True) (fun p => ans p.1) fun p => tosses p.2.1.n

theorem quick_coin : QuickCoins Γ fun _ => (⊤ : AllowedAnswers coinSig) := .coin .var
theorem quick_ask : QuickCoins Γ fun i => askAns (O := O i) (bd i) := feas_toss .var

theorem QuickCoins.query (h : QuickCoins Γ ans) {pace : Pace} {P} :
    Feas (Γ.query (fun _ => coinSig) P) (fun p => ans p.1) fun p => tosses p.2.1 :=
  Feas.brisk (Feas.le (Δ := Γ.query (fun _ => coinSig) P) h
    ((@Ctx.Le.ext _ _ _ (fun _ => ⟨InterfaceCode.q (S := coinSig)⟩) _ _ .refl).cut (x := fun p => UnaryNumber.mk p.2.1)
      (@Poly.var _ _ (fun _ => ⟨InterfaceCode.q (S := coinSig)⟩) _) fun _ => trivial)) ⟨_, .const 1,
    fun _ => (HasCoins.events ..).trans_eq Nat.cast_one.symm⟩

theorem _root_.QL.Feas.coined {pace : Pace} {t : ∀ i, Alg coinSig (γ i)} (ht : Feas Γ (fun _ => ⊤) t)
    (hc : QuickCoins Γ ans) : Feas Γ ans fun i => (t i).coined :=
  ht.subst (QuickCoins.query hc) (fun _ _ _ _ _ => trivial) fun _ => HasCoins.event

@[poly] theorem brisk_coined_ask {t : ∀ i, Alg coinSig (γ i)} (ht : Brisk Γ (fun _ => ⊤) t) :
    Brisk Γ (fun i => askAns (O := O i) (bd i)) fun i => (t i).coined := ht.coined quick_ask

variable {t : ∀ i, Alg (Ask (I i) (O i)) (γ i)} {s : ∀ i x, Alg (S i) (Option (O i x))}

theorem _root_.QL.Feas.via_ask {pace : Pace} (ht : Feas Γ (fun i => askAns (bd i)) t) (hc : QuickCoins Γ ans)
    (hb : PolyU (Γ.ext I fun i x => (t i).Asked (askAns (bd i)) (.inr x)) fun p => bd p.1 p.2.1)
    (hs : Feas (Γ.ext I fun i x => (t i).Asked (askAns (bd i)) (.inr x)) (fun p => ans p.1) fun p => s p.1 p.2.1) :
    Feas Γ ans fun i => (t i).via (bd i) (s i) :=
  ht.subst (.query_add (S := fun _ => coinSig) (S' := fun i => askSig (I i) (O i)) (h := fun i => serve (bd i) (s i))
    (QuickCoins.query hc) (by poly [serve])) (fun _ q _ => sure_serve q) fun _ => event_serve

variable [∀ i x, Dec (O i x)] [∀ i x, Dec (O' i x)]

/-- The oracle is answered by texts in any interface with coins. -/
theorem Fast.brisk_via (ht : Fast Γ bd t) (hc : QuickCoins Γ ans)
    (hs : Brisk (Γ.ext I fun i x => (t i).Asked (askAns (bd i)) (.inr x)) (fun p => ans p.1) fun p => s p.1 p.2.1) :
    Brisk Γ ans fun i => (t i).via (bd i) (s i) := ht.brisk.via_ask hc ht.bound hs

/-- Reductions are composed. -/
theorem Fast.via {s : ∀ i x, Alg (Ask (I' i) (O' i)) (Option (O i x))} {P' : ∀ i, I' i → Prop} (ht : Fast Γ bd t)
    (hs : Brisk (Γ.ext I fun i x => (t i).Asked (askAns (bd i)) (.inr x)) (fun p => askAns (bd' p.1)) fun p =>
      s p.1 p.2.1) (hr : Readable Γ O' bd' P')
    (asks : ∀ i x, (t i).Asked (askAns (bd i)) (.inr x) → ∀ y, (s i x).Asked (askAns (bd' i)) (.inr y) → P' i y := by
      intros; exact trivial) : Fast Γ bd' fun i => (t i).via (bd i) (s i) :=
  .of_brisk (ht.brisk_via quick_ask hs) hr fun i y =>
    Asks.via (S := Ask (I' i) (O' i)) (ok := Sum.elim ⊤ (P' i)) asks_toss
    (fun x o => fun | .inl _, _ => trivial | .inr y, o' => asks i x o y o') (.inr y)

/-- A reduction with a probabilistic solver is a probabilistic algorithm. -/
theorem Fast.coin_via {s : ∀ i x, Alg coinSig (Option (O i x))} (ht : Fast Γ bd t)
    (hs : Brisk (Γ.ext I fun i x => (t i).Asked (askAns (bd i)) (.inr x)) (fun _ => ⊤) fun p => s p.1 p.2.1) :
    Brisk Γ (fun _ => ⊤) fun i => (t i).via (bd i) (s i) := ht.brisk_via (ans := fun _ => ⊤) quick_coin hs

end QL.Common
