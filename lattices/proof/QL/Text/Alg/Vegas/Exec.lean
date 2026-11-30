/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Chance

/-! # Executions with answers that are functions of the history -/

public section

namespace QL.Counting

open Alg

variable {S : Interface} {α β γ : Type}

/-- Answers that are functions of the history. -/
abbrev Replies (S : Interface) : Type := History S → ∀ q, S.Answer q

/-- After the end `x` of a part, the rest `k` is executed, unless the part was stopped. -/
@[expose] def resume (x : Run S α) (k : α → History S → ℕ → Run S β) : Run S β :=
  x.out.elim ⟨none, x.history, x.rounds⟩ fun a => k a x.history x.rounds

/-- At most `n` rounds of a loop. -/
@[expose] def execLoop (body : γ → History S → ℕ → Run S (γ ⊕ α)) : ℕ → γ → History S → ℕ → Run S α
  | 0, _, h, r => ⟨none, h, r⟩
  | n + 1, s, h, r => resume (body s h (r + 1)) (Sum.elim (execLoop body n) fun a h r => ⟨some a, h, r⟩)

/-- The execution with the answers `D`, stopped without output when a loop has made `n` rounds. -/
@[expose] def exec (D : Replies S) (n : ℕ) : {α : Type} → Alg S α → History S → ℕ → Run S α
  | _, .pure a, h, r => ⟨some a, h, r⟩
  | _, .note _, h, r => ⟨some (), h, r⟩
  | _, .ask q, h, r => ⟨some (D h q), ⟨q, D h q⟩ :: h, r⟩
  | _, .bind t k, h, r => resume (exec D n t h r) fun a => exec D n (k a)
  | _, .loop b s, h, r => execLoop (fun s => exec D n (b s)) n s h r

/-- The end `x` comes after the history `h` and `r` rounds. -/
structure After (h : History S) (r : ℕ) (x : Run S α) : Prop where
  suffix : h <:+ x.history
  le : r ≤ x.rounds

private theorem After.resume {h : History S} {r} {x : Run S α} {k : α → History S → ℕ → Run S β}
    (hx : After h r x) (hk : ∀ a h r, After h r (k a h r)) : After h r (resume x k) := by
  obtain ⟨_ | a, h', r'⟩ := x
  exacts [⟨hx.1, hx.2⟩, ⟨hx.1.trans (hk a h' r').1, hx.2.trans (hk a h' r').2⟩]

private theorem after_execLoop {body : γ → History S → ℕ → Run S (γ ⊕ α)} (hb : ∀ s h r, After h r (body s h r))
    (m s h r) : After h r (execLoop body m s h r) := by
  induction m generalizing s h r with
  | zero => exact ⟨List.suffix_rfl, le_rfl⟩
  | succ m ih =>
    have := (hb s h (r + 1)).resume (k := Sum.elim (execLoop body m) fun a h r => ⟨some a, h, r⟩)
      fun | .inl s => ih s | .inr a => fun _ _ => ⟨List.suffix_rfl, le_rfl⟩
    exact ⟨this.1, r.le_succ.trans this.2⟩

theorem after_exec (D : Replies S) (n) (t : Alg S α) (h r) : After h r (exec D n t h r) := by
  induction t generalizing h r with
  | pure | note => exact ⟨List.suffix_rfl, le_rfl⟩
  | ask q => exact ⟨List.suffix_cons .., le_rfl⟩
  | bind t k ih ih' => exact (ih h r).resume ih'
  | loop b s ih => exact after_execLoop ih n s h r

section EndAlike

variable {S₁ : Interface} (R Q : History S₁ → ℕ → History S → ℕ → Prop) (Bad : History S → Prop)

/-- Two executions end alike (`R`), or the first was stopped earlier (`Q`), or the second has met an exception. -/
@[expose] def EndAlike (x : Run S₁ α) (y : Run S α) : Prop :=
  x.out = y.out ∧ R x.history x.rounds y.history y.rounds ∨ x.out = none ∧ Q x.history x.rounds y.history y.rounds ∨
    Bad y.history

variable {R Q Bad} (hR : ∀ k r h r', R k r h r' → R k (r + 1) h (r' + 1))
  (hQ : ∀ k r h r' h₁ r₁, Q k r h r' → h <:+ h₁ → r' ≤ r₁ → Q k r h₁ r₁) (hB : ∀ h h₁, Bad h → h <:+ h₁ → Bad h₁)

include hQ hB in
private theorem EndAlike.resume {x : Run S₁ α} {y : Run S α} (h : EndAlike R Q Bad x y) {f g}
    (hg : ∀ a h r, After h r (g a h r : Run S β))
    (hs : ∀ a k r h r', R k r h r' → EndAlike R Q Bad (f a k r) (g a h r')) :
    EndAlike R Q Bad (resume x f) (resume y g) := by
  have a : After y.history y.rounds (Counting.resume y g) := .resume ⟨List.suffix_rfl, le_rfl⟩ hg
  obtain ⟨o, k, r⟩ := x
  obtain ⟨e, h⟩ | ⟨rfl, h⟩ | h := h
  · obtain ⟨_ | a, _, _⟩ := y <;> subst e
    exacts [.inl ⟨rfl, h⟩, hs _ _ _ _ _ h]
  · exact .inr (.inl ⟨rfl, hQ _ _ _ _ _ _ h a.1 a.2⟩)
  · exact .inr (.inr (hB _ _ h a.1))

include hR hQ hB in
/-- What holds for each call `q` and the text `f q` that replaces it holds for the whole executions. -/
theorem endAlike_subst {D₁ : Replies S₁} {D : Replies S} {n} {f : ∀ q, Alg S₁ (S.Answer q)}
    (hf : ∀ q k r h r', R k r h r' → EndAlike R Q Bad (exec D₁ n (f q) k r) (exec D n (.ask q) h r')) (t : Alg S α)
    {k r h r'} (e : R k r h r') : EndAlike R Q Bad (exec D₁ n (t.subst f) k r) (exec D n t h r') := by
  induction t generalizing k r h r' with
  | pure a => exact .inl ⟨rfl, e⟩
  | note => exact .inl ⟨rfl, e⟩
  | ask q => exact hf _ _ _ _ _ e
  | bind t c ih ih' => exact (ih e).resume hQ hB (fun _ => after_exec D n _) fun a _ _ _ _ => ih' a
  | loop b s ih =>
    suffices ∀ m s k r h r', R k r h r' → EndAlike R Q Bad (execLoop (fun s => exec D₁ n ((b s).subst f)) m s k r)
      (execLoop (fun s => exec D n (b s)) m s h r') from this n s k r h r' e
    intro m
    induction m with
    | zero => exact fun _ _ _ _ _ e => .inl ⟨rfl, e⟩
    | succ m ihm =>
      exact fun s k r h r' e => (ih s (hR _ _ _ _ e)).resume hQ hB
        (fun | .inl s => after_execLoop (fun _ => after_exec D n _) m s
             | .inr a => fun _ _ => ⟨List.suffix_rfl, le_rfl⟩)
        fun | .inl s => ihm s | .inr a => fun _ _ _ _ e => .inl ⟨rfl, e⟩

end EndAlike

/-- The end of an execution, with the image of its history. -/
@[expose] def push {S₁ : Interface} (φ : History S₁ → History S) (x : Run S₁ α) : Run S α :=
  ⟨x.out, φ x.history, x.rounds⟩

/-- Two ways to replace the calls of a text, whose laws correspond under a map `φ` of the histories. -/
theorem run_subst_map {S₀ S₁ : Interface} {φ : History S₁ → History S} {O : S.Oracle} {O₁ : S₁.Oracle} {n}
    {f : ∀ q, Alg S (S₀.Answer q)} {f₁ : ∀ q, Alg S₁ (S₀.Answer q)}
    (hf : ∀ q k r, (f q).run O n (φ k) r = ((f₁ q).run O₁ n k r).map (push φ)) (t : Alg S₀ α) (k r) :
    (t.subst f).run O n (φ k) r = ((t.subst f₁).run O₁ n k r).map (push φ) := by
  induction t generalizing k r with
  | pure a => exact (PMF.pure_map (push φ) ⟨some a, k, r⟩).symm
  | note => exact (PMF.pure_map (push φ) ⟨some (), k, r⟩).symm
  | ask q => exact hf q k r
  | bind t c ih ih' =>
    simp only [subst, run, ih, PMF.bind_map, PMF.map_bind]
    congr 1
    funext ⟨o, k, r⟩
    cases o
    exacts [(PMF.pure_map (push φ) ⟨none, k, r⟩).symm, ih' ..]
  | loop b s ih =>
    suffices ∀ m s k r, runLoop (fun s => ((b s).subst f).run O n) m s (φ k) r =
      (runLoop (fun s => ((b s).subst f₁).run O₁ n) m s k r).map (push φ) from this n s k r
    intro m
    induction m with
    | zero => exact fun _ k r => (PMF.pure_map (push φ) ⟨none, k, r⟩).symm
    | succ m ihm =>
      intro s k r
      simp only [runLoop, ih, PMF.bind_map, PMF.map_bind]
      congr 1
      funext ⟨o, k, r⟩
      obtain _ | s | a := o
      exacts [(PMF.pure_map (push φ) ⟨none, k, r⟩).symm, ihm .., (PMF.pure_map (push φ) ⟨some a, k, r⟩).symm]

end QL.Counting
