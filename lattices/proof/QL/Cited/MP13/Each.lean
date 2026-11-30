/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Draw.Lattice.Bits
public import QL.Data.Index.Chunks
public import QL.LinAlg.Integer.Content
import QL.Run.Texts.Ask
public import QL.Text.Alg.Course.Meets
import Crypto.Util.List
import QL.Text.Alg.Law.Weights

/-! # The law of the output of a text; outputs, calls and events in one judgment -/

public section

/-- The law of `Alg.forEachUntil`. -/
@[expose] noncomputable def PMF.upto {α β σ : Type} : List β → σ → (β → σ → PMF (σ ⊕ α)) → PMF (σ ⊕ α)
  | [], s, _ => .pure (.inl s)
  | x :: l, s, f => (f x s).bind fun r => r.elim (fun s => PMF.upto l s f) fun a => .pure (.inr a)

namespace QL.Alg

variable {S : Interface} {α β γ σ : Type} {ans : AllowedAnswers S} {ok : S.Query → Prop} {l : List β}

theorem Law.upto {L : Laws S} {f : β → σ → Alg S (σ ⊕ α)} {κ : β → σ → PMF (σ ⊕ α)}
    (h : ∀ x s, (f x s).Dist L (κ x s)) (s : σ) : (Alg.forEachUntil l s f).Dist L (.upto l s κ) := by
  induction l generalizing s with
  | nil => exact fun g => by rw [wp_forEachUntil_nil (L.good 0), zero_add, PMF.upto, PMF.tsum_pure_mul]
  | cons x l ih =>
    have round : ((f x s).bind (Sum.elim (Alg.forEachUntil l · f) fun a => .pure (.inr a))).Dist L
        (.upto (x :: l) s κ) := (h x s).bind fun | .inl s, _ => ih s | .inr a, _ => .pure _
    intro g
    rw [wp_forEachUntil_cons (L.good 0), zero_add, ← round g, wp_bind]
    congr with (_ | _) <;> rfl

/-- `t` halts with probability one. -/
abbrev HasLaw [Inhabited α] (O : ∀ q, PMF (S.Answer q)) (t : Alg S α) : Prop := t.Dist (.one O) (t.law (.one O))

theorem Law.halts [Inhabited α] {O : ∀ q, PMF (S.Answer q)} {t : Alg S α} {μ : PMF α} (h : t.Dist (.one O) μ) :
    t.HasLaw O := Lawful.dist ⟨μ, h⟩

theorem Meets.halts [Inhabited α] {O : ∀ q, PMF (S.Answer q)} {t : Alg S α} {c e P} (h : Meets ans ok t c e P)
    [(Laws.one O).Within ans] : t.HasLaw O := h.exists_dist.elim fun _ => Law.halts

/-- The outputs satisfy `R`, the calls are `ok`, and there are at most `u^k` calls and `u^k` rounds. -/
abbrev Fine (ans : AllowedAnswers S) (ok : S.Query → Prop) (u : ℕ) (t : Alg S α) (k : ℕ) (R : α → Prop) : Prop :=
  Meets ans ok t (u ^ k) (u ^ k) R

theorem Sure.mapA_mem {f : β → Alg S γ} {R : β → γ → Prop} (h : ∀ x ∈ l, (f x).Sure ans (R x)) :
    (Alg.mapA l f).Sure ans fun r => r.length = l.length ∧ ∀ y ∈ r, ∃ x ∈ l, R x y :=
  (Sure.mapA h).mono fun _ h => ⟨h.length_eq.symm, fun _ => Crypto.forall₂_mem_right h⟩

namespace Fine

variable {u a b k : ℕ} {t : Alg S α} {R : α → Prop} {Q : β → Prop}

theorem pure {x : α} (h : R x) : Fine ans ok u (.pure x) k R := Meets.pure h

theorem map {g : α → β} (h : Fine ans ok u t k R) (hg : ∀ x, R x → Q (g x)) :
    Fine ans ok u (t >>= fun x => Pure.pure (g x)) k Q := Meets.map h hg

theorem last [Enc β] {line} {g : α → β} (h : Fine ans ok u t k R) (hg : ∀ x, R x → Q (g x)) :
    Fine ans ok u (t >>= fun x => .step line (g x)) k Q := Meets.bind h fun x hx => .step (c := 0) (e := 0) (hg x hx)

theorem ite {c : Prop} [Decidable c] {t' : Alg S α} (h : c → Fine ans ok u t k R) (h' : ¬c → Fine ans ok u t' k R) :
    Fine ans ok u (if c then t else t') k R := by
  split <;> simp_all

private theorem add_self_le (hu : 2 ≤ u) : u ^ k + u ^ k ≤ u ^ (k + 1) := by
  rw [pow_succ', ← two_mul]
  gcongr

variable [hu : u.AtLeastTwo]

theorem le_exp (h : Fine ans ok u t a R) (e : a ≤ b := by omega) : Fine ans ok u t b R :=
  have le : u ^ a ≤ u ^ b := Nat.pow_le_pow_right (NeZero.pos u) e
  Meets.le h le le

theorem ask {q : S.Query} {R : S.Answer q → Prop} (h : ok q) (hR : ∀ x, ans q x → R x) : Fine ans ok u (.ask q) k R :=
  (Meets.call h).mono (Nat.one_le_pow _ _ (NeZero.pos u)) zero_le hR

theorem bind {f : α → Alg S β} (h : Fine ans ok u t k R) (hf : ∀ x, R x → Fine ans ok u (f x) k Q) :
    Fine ans ok u (t >>= f) (k + 1) Q := (Meets.bind h hf).le (add_self_le hu.prop) (add_self_le hu.prop)

private theorem count {n : ℕ} (hn : n ≤ u ^ a) : n * (u ^ b + 1) + 1 ≤ u ^ (a + b + 2) := by
  have rounds_pos : 1 ≤ u ^ a := Nat.one_le_pow _ _ (NeZero.pos u)
  have body_pos : 1 ≤ u ^ b := Nat.one_le_pow _ _ (NeZero.pos u)
  calc n * (u ^ b + 1) + 1 ≤ u ^ a * (u ^ b + u ^ b) + u ^ a * u ^ b := by gcongr; exact Nat.mul_pos rounds_pos body_pos
    _ ≤ u ^ a * u ^ b * 2 ^ 2 := by linarith [Nat.zero_le (u ^ a * u ^ b)]
    _ ≤ u ^ a * u ^ b * u ^ 2 := by gcongr; exact hu.prop
    _ = _ := by rw [pow_add, pow_add]

theorem mapA {f : β → Alg S γ} {R : β → γ → Prop} (hl : l.length ≤ u ^ a) (h : ∀ x ∈ l, Fine ans ok u (f x) b (R x)) :
    Fine ans ok u (Alg.mapA l f) (a + b + 2) fun r => r.length = l.length ∧ ∀ y ∈ r, ∃ x ∈ l, R x y :=
  (Meets.mapA h).mono (le_trans (by nlinarith) (count hl)) (count hl) fun _ h =>
    ⟨h.length_eq.symm, fun _ => Crypto.forall₂_mem_right h⟩

theorem upto {f : β → σ → Alg S (σ ⊕ α)} {s : σ} (I : ℕ → σ → Prop) (hl : l.length ≤ u ^ a) (h₀ : I 0 s)
    (h : ∀ j x s, j < l.length → I j s → Fine ans ok u (f x s) b (Sum.elim (I (j + 1)) R)) :
    Fine ans ok u (forEachUntil l s f) (a + b + 2) (Sum.elim (I l.length) R) :=
  (Meets.forEachUntil (fun v => I v.length) h₀ fun v x w s e hs => by
    simpa using h v.length x s (by simp [e]) hs).le (le_trans (by nlinarith) (count hl)) (count hl)

theorem loop {f : σ → Alg S (σ ⊕ α)} {s : σ} (I : σ → Prop) (m : σ → ℕ) (hm : m s + 1 ≤ u ^ a) (h₀ : I s)
    (h : ∀ s, I s → Fine ans ok u (f s) b (Sum.elim (fun s' => I s' ∧ m s' < m s) R)) :
    Fine ans ok u (.loop f s) (a + b + 2) R :=
  (Meets.loop_measure I m h₀ h).le (le_trans (by nlinarith) (count hm)) ((Nat.le_succ _).trans (count hm))

end Fine

end QL.Alg
