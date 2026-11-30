/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Party.Eff.Serving
import QL.Run.Party.Texts.Lines
public import QL.Run.Party.Texts.Basic
import QL.Data.Basic.Prefix

/-! # The party to which an algorithm unfolds is carried out, its records included -/

public section

namespace QL

open Cryptography Process QL.BinaryTree Alg Tape
open scoped ENNReal

/-! ## Calls and records go to the host -/

/-- The interpreter `I` turns calls and records into calls of its host; a record that costs at most `M` is read by the
program `p` in at most `s` steps. -/
private structure Exposes (p I : BinaryTree) (s M : ℕ) : Prop extends
    Interprets special (fun _ v c => if c.hd.hd = nil then circ ⫶ (nil ⫶ nil) ⫶ nil ⫶ v else comp p circ ⫶ v)
      (fun _ _ _ l r => nil ⫶ r ⫶ l) (fun _ v => v) I s where
  read : ∀ w, noteCost w ≤ M → Eval p (enc w.prefixCode) ((nil ⫶ nil) ⫶ (nil ⫶ nil) ⫶ w) s

private theorem exists_exposes : ∃ᵈ (p : BinaryTree) (I : BinaryTree), ∃ τ : ℕ → ℕ,
    (∀ (Γ : Ctx) M, PBd Γ M → PBd Γ fun i => τ (M i)) ∧ ∀ M, Exposes p I (τ M) M := by
  have yes {Γ : Ctx} : Poly Γ fun _ => nil ⫶ nil := .const _
  obtain ⟨p, t, ht, parses⟩ := (yes.val_cons (yes.val_cons (Poly.self (δ := List Bool)).val_parse)).1
  obtain ⟨t, ht, mono, le⟩ := ht.exists_mono
  obtain ⟨I, s, hs, H⟩ := exists_interprets (trap := special) (back := fun _ _ _ l r => nil ⫶ r ⫶ l)
    (go := fun _ v c => if c.hd.hd = nil then circ ⫶ (nil ⫶ nil) ⫶ nil ⫶ v else comp p circ ⫶ v) (out := fun _ v => v)
  refine ⟨p, I, fun M => s + t M, fun Γ M hM => (hs Γ).add (ht.via M hM),
    fun M => ⟨H.mono le_self_add, fun w cheap => ?_⟩⟩
  have short : leafCount w.prefixCode ≤ M := (leafCount_bits_le _).trans (by unfold noteCost at cheap; omega)
  simpa only [BinaryTree.parse_prefixCode] using! (parses w.prefixCode).mono (le_add_left ((le _).trans (mono short)))

/-- The interpreter plays the text, its records included. -/
private theorem Exposes.played {S : Interface} [InterfaceCode S] {α : Type} [Enc α] {p I s M} (H : Exposes p I s M)
    (ans : AllowedAnswers S) (k) : Played ans (fun m v l (w : Text S α) =>
      Plays (ans.add ⊤) k (m * (3 * s + 2) + s) (nil ⫶ v ⫶ l) (I ⫶ k) w) circ M where
  mono h le := h.mono (by gcongr)
  step {m v c l _} hc plain h := (h.pre (H.step nil v l k hc (special_eq_nil c hc plain))).mono (by nlinarith)
  call {m q l _} h :=
    have ⟨_, enter, leave⟩ := H.handed nil (InterfaceCode.q q) l k (c := circ) (by decide) (by decide)
    (Plays.ask (S := S ⊞ markSig) (q := .inl q) enter.loose fun a ha => (h a ha).pre (leave _)).mono (by nlinarith)
  note {m x l _} short h :=
    have ⟨R, enter, leave⟩ := H.handed nil (enc x.prefixCode) l k (c := noteC) (by decide) (by decide)
    (Plays.ask (S := S ⊞ markSig) (q := .inr x) (enter.trans ((H.read x short).andThen circ R)).loose
      fun _ _ => h.pre (leave _)).mono (by nlinarith)

/-- Each call and each record takes a step. -/
private theorem played_fair {S : Interface} [InterfaceCode S] {α : Type} (ans : AllowedAnswers S) (M) :
    Played ans (fun m _ _ (w : Text S α) => w.Fair (ans.add ⊤) m) circ M where
  mono h le := h.mono le
  step _ _ h := h.mono (Nat.le_succ _)
  call {_ q _ _} h := .ask (S := S ⊞ markSig) (q := .inl q) h
  note {_ x _ _} _ h := .ask (S := S ⊞ markSig) (q := .inr x) fun _ _ => h

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {β : Γ.ι → Type} [∀ i, Enc (β i)]
  {ans : ∀ i, AllowedAnswers (S i)} {t : ∀ i, Alg (S i) (β i)} {u : ∀ i, Text (S i) (β i)} {ex : Γ.ι → Bool}

/-- The tree machine plays the party to which an algorithm unfolds, its records included. -/
theorem Brisk.runs_unfolds (h : Brisk Γ ans t) (unfolds : ∀ i, (t i).Unfolds (ans i) (u i)) :
    Cryptography.Runs Γ (fun i => (ans i).add ⊤) u := by
  obtain ⟨c, K, L, Z, hK, hL, hZ, sim⟩ := h.simY
  obtain ⟨E, hE, events⟩ := h.events
  obtain ⟨m, hm, asks⟩ := h.asks
  obtain ⟨r, hr, records⟩ := h.records (pace := .brisk)
  obtain ⟨p, I, τ, bound, H⟩ := exists_exposes
  obtain ⟨start, _, time, starts⟩ := (Computes.const nil).cons
    (((Computes.const (Γ := Γ) circ).cons .inp).cons (.const (c ⫶ nil)))
  have finishes i k := (unfolds i).played ((H (16 * Z i)).played _ k) (sim i) (events i) le_rfl
    fun _ => .ret (((H (16 * Z i)).halt nil _ k).mono (by omega)).loose
  have each := bound Γ _ ((PBd.const 16).mul hZ)
  have steps := hK.add ((hL.add (.const 1)).mul hE)
  have all := (steps.mul (((PBd.const 3).mul each).add (.const 2))).add each
  refine .of_plays ⟨comp start I, _, (time.add (.const 1)).add all, fun i k => (finishes i k).via (starts i)⟩
    ⟨_, steps, fun i => (unfolds i).played (k := nil) (played_fair _ _) (sim i) (events i) le_rfl fun _ => .ret⟩
    (h.small.mono fun i _ => (unfolds i).out.1) ⟨_, (hm.max hr).add (.const 2), fun i => ?_⟩
  rintro (q | x) o
  · have := asks i q ((unfolds i).asked.1 o)
    change 1 + (InterfaceCode.q q).size ≤ _
    omega
  · have : x.size ≤ r i := records i x ((unfolds i).noted o)
    change 1 + 1 + x.size ≤ _
    omega

/-- The party to which an algorithm unfolds is carried out, its records included. -/
theorem Brisk.unfolds (h : Brisk Γ ans t) (unfolds : ∀ i, (t i).Unfolds (ans i) (u i)) : EffT Γ ex ans u :=
  .of_runs (h.runs_unfolds unfolds)

/-- An algorithm with polynomially many calls and rounds, as a text. -/
theorem Brisk.unfold [∀ i, Nonempty (β i)] (h : Brisk Γ ans t) (total : ∀ i q, ∃ a, ans i q a) :
    EffT Γ ex ans fun i => (t i).unfold (ans i) :=
  h.unfolds fun i => unfolds_unfold (total i) (h.events_ne_top i)

end QL
