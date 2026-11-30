/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Log
public import QL.Text.Alg.Cost.Basic

/-! # The log of an execution

A loop of an algorithm is named by its position in the text. The log of an execution, or of an initial part of one,
records when a loop is entered and when a round of it ends without an output, so that another round follows. -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S : Interface} {α β σ : Type}

variable {ans : AllowedAnswers S} {t : Alg S α} {k : α → Alg S β} {b : σ → Alg S (σ ⊕ α)} {s : σ} {a : α}
  {l : List Entry}

theorem Logs.out (h : t.Logs ans l (some a)) : t.Out ans a := by
  induction t generalizing l with
  | pure | note => exact h.2 a rfl
  | ask => exact h.2 a rfl
  | bind t k ih ih' =>
    obtain ⟨_, _, _, ⟨⟩⟩ | ⟨_, x, _, h₁, h₂, -⟩ := h
    exact ⟨x, ih h₁, ih' x h₂⟩
  | loop b s ih =>
    obtain ⟨l, h, -⟩ := h
    generalize e : some a = o at h
    induction h with
    | within => cases e
    | stop h => cases e; exact .stop (ih _ h)
    | more h _ ih' => exact (ih _ h).more (ih' e)

/-- The executions that are logged with an output are those of `Out`. -/
theorem exists_logs : (∃ l, t.Logs ans l (some a)) ↔ t.Out ans a := by
  refine ⟨fun ⟨_, h⟩ => h.out, fun h => ?_⟩
  induction t with
  | pure | note => exact ⟨_, rfl, fun _ e => Option.some.inj e ▸ h⟩
  | ask => exact ⟨_, rfl, fun _ e => Option.some.inj e ▸ h⟩
  | bind t k ih ih' =>
    obtain ⟨x, h₁, h₂⟩ := h
    have ⟨_, h₁⟩ := ih h₁; have ⟨_, h₂⟩ := ih' x h₂
    exact ⟨_, .inr ⟨_, _, _, h₁, h₂, rfl⟩⟩
  | loop b s ih =>
    suffices ∃ l, LogRounds (fun s => (b s).Logs ans) s l (some a) from have ⟨_, h⟩ := this; ⟨_, _, h, rfl⟩
    exact h.loop_rec (fun _ o => (ih _ o).elim fun _ h => ⟨_, .stop h⟩) fun _ _ o _ ⟨_, h'⟩ =>
      (ih _ o).elim fun _ h => ⟨_, .more h h'⟩

private theorem mem_under {d x} : x ∈ under d l ↔ ∃ p, (p, x.2) ∈ l ∧ x.1 = d :: p := by grind [under]

/-- The entries of a log belong to loops that are executed at their positions. -/
theorem Logs.part {o p m} (h : t.Logs ans l o) (hm : (p, m) ∈ l) :
    ∃ (σ β : Type) (b : σ → Alg S (σ ⊕ β)) (s : σ), t.Part ans p ⟨β, loop b s⟩ := by
  induction t generalizing l p with
  | pure | note => simp [h.1] at hm
  | ask => simp [h.1] at hm
  | bind t k ih ih' =>
    obtain ⟨_, h, rfl, -⟩ | ⟨_, x, _, h, h', rfl⟩ := h
    · obtain ⟨p, hm, rfl⟩ := mem_under.1 hm; exact ih h hm
    · obtain hm | hm := List.mem_append.1 hm <;> obtain ⟨p, hm, rfl⟩ := mem_under.1 hm
      exacts [ih h hm, have ⟨_, _, _, _, e⟩ := ih' x h' hm; ⟨_, _, _, _, x, h.out, e⟩]
  | loop b s ih =>
    obtain ⟨l, h, rfl⟩ := h
    obtain rfl | hp := eq_or_ne p []
    · exact ⟨_, _, b, s, rfl⟩
    replace hm : (p, m) ∈ l := by simpa [hp] using hm
    have one {s l o} (h : (b s).Logs ans l o) (hm : (p, m) ∈ under .body l) :
        ∃ (σ β : Type) (b' : σ → Alg S (σ ⊕ β)) (s' : σ), (loop b s).Part ans p ⟨β, loop b' s'⟩ := by
      obtain ⟨p, hm, rfl⟩ := mem_under.1 hm
      exact have ⟨_, _, _, _, e⟩ := ih s h hm; ⟨_, _, _, _, s, .refl, e⟩
    induction h with
    | within h => exact one h hm
    | stop h => exact one h hm
    | more h _ ih' =>
      obtain hm | hm := List.mem_append.1 hm
      · exact one h hm
      · obtain ⟨_, _, _, _, e⟩ := ih' (by simpa [hp] using hm)
        obtain _ | ⟨_ | _ | _, p⟩ := p
        exacts [(hp rfl).elim, e.elim, e.elim, have ⟨s, r, e⟩ := e; ⟨_, _, _, _, s, .head h.out r, e⟩]

private theorem exists_none (t : Alg S α) : ∃ l, t.Logs ans l none := by
  induction t with
  | pure | note => exact ⟨_, rfl, nofun⟩
  | ask => exact ⟨_, rfl, nofun⟩
  | bind t k ih => exact have ⟨_, h⟩ := ih; ⟨_, .inl ⟨_, h, rfl, rfl⟩⟩
  | loop b s ih => exact have ⟨_, h⟩ := ih s; ⟨_, _, .within h, rfl⟩

/-- In every execution the entry `x` occurs at most `n` times, and at most `n - g a` times if the output is `a`. -/
@[expose] def Counts (ans : AllowedAnswers S) (t : Alg S α) (x : Entry) (n : ℕ) (g : α → ℕ) : Prop :=
  ∀ l o, t.Logs ans l o → l.count x + o.elim 0 g ≤ n

variable {p : List Dir} {m : Mark} {n : ℕ} {d d' : Dir}

@[simp] private theorem count_under : (under d l).count (d' :: p, m) = if d = d' then l.count (p, m) else 0 := by
  induction l <;> grind [under]

@[simp] private theorem count_under_nil : (under d l).count ([], m) = 0 := by induction l <;> grind [under]

namespace Counts

theorem le {x o} {g : α → ℕ} (h : t.Counts ans x n g) (hl : t.Logs ans l o) : l.count x ≤ n :=
  (Nat.le_add_right ..).trans (h l o hl)

theorem pure {x} {g : α → ℕ} (h : g a ≤ n) : (pure a : Alg S α).Counts ans x n g := by
  rintro _ (_ | o) ⟨rfl, e⟩
  exacts [Nat.zero_le _, by simpa [e o rfl] using h]

theorem first {g : α → ℕ} {g' : β → ℕ} (h : t.Counts ans (p, m) n g)
    (hk : ∀ a, t.Out ans a → (k a).Sure ans (g' · ≤ g a)) : (t.bind k).Counts ans (.first :: p, m) n g' := by
  rintro _ o (⟨l, hl, rfl, rfl⟩ | ⟨l, a, l', hl, hl', rfl⟩)
  · simpa using h _ _ hl
  · have := h _ _ hl
    cases o with
    | none => simp at this ⊢; omega
    | some y =>
      have := hk a hl.out y hl'.out
      simp at *
      omega

theorem rest {g : β → ℕ} (h : ∀ a, t.Out ans a → (k a).Counts ans (p, m) n g) :
    (t.bind k).Counts ans (.rest :: p, m) n g := by
  rintro _ o (⟨l, hl, rfl, rfl⟩ | ⟨l, a, l', hl, hl', rfl⟩)
  exacts [by simp, by simpa using h a hl.out _ _ hl']

variable {g : α → ℕ} (I : σ → Prop) (μ : σ → ℕ) (h₀ : I s)

theorem enter (hn : 0 < n) (h : (loop b s).Sure ans (g · < n)) : (loop b s).Counts ans ([], .enter) n g := by
  intro _ o hl
  have ho : o.elim 0 g < n := by cases o; exacts [hn, h _ hl.out]
  obtain ⟨l, hl, rfl⟩ := hl
  suffices l.count ([], .enter) = 0 by simp [this]; omega
  clear ho h
  induction hl <;> simp [*]

include h₀

theorem again (h : ∀ s, I s → (b s).Sure ans (Sum.elim (fun s' => I s' ∧ μ s' < μ s) (g · ≤ μ s))) :
    (loop b s).Counts ans ([], .again) (μ s) g := by
  rintro _ o ⟨l, hl, rfl⟩
  rw [List.count_cons_of_ne (by simp)]
  induction hl with
  | within => simp
  | stop hl => simpa using h _ h₀ _ hl.out
  | more hl _ ih =>
    have ⟨a, b⟩ := h _ h₀ _ hl.out
    have := ih a
    simp
    omega

theorem body (hI : ∀ s s', I s → (b s).Out ans (.inl s') → I s')
    (h : ∀ s, I s → (b s).Counts ans (p, m) (μ s) (Sum.elim μ g)) : (loop b s).Counts ans (.body :: p, m) (μ s) g := by
  rintro _ o ⟨l, hl, rfl⟩
  rw [List.count_cons_of_ne (by simp)]
  induction hl with
  | within hl => simpa using h _ h₀ _ _ hl
  | stop hl => simpa using h _ h₀ _ _ hl
  | more hl _ ih =>
    have := h _ h₀ _ _ hl
    have := ih (hI _ _ h₀ hl.out)
    simp at *
    omega

end Counts

theorem Counts.step [Enc α] {line a} {g : β → ℕ} (h : (k a).Counts ans (p, m) n g) :
    ((Alg.step line a).bind k).Counts ans (.rest :: p, m) n g := .rest fun _ o => out_step.1 o ▸ h

theorem part_step [Enc α] {line a u} : ((Alg.step line a).bind k).Part ans (.rest :: p) u ↔ (k a).Part ans p u := by
  simp [Alg.Part]

/-! ## From counts to expected costs -/

/-- A complete execution is an initial part of itself. -/
theorem Logs.forget {o} (h : t.Logs ans l o) : t.Logs ans l none := by
  induction t generalizing l with
  | pure => exact ⟨h.1, nofun⟩
  | ask => exact ⟨h.1, nofun⟩
  | note => exact ⟨h.1, nofun⟩
  | bind t k _ ih =>
    obtain ⟨_, h, e, -⟩ | ⟨_, x, _, h₁, h₂, e⟩ := h
    exacts [.inl ⟨_, h, e, rfl⟩, .inr ⟨_, x, _, h₁, ih x h₂, e⟩]
  | loop b s ih =>
    obtain ⟨l, h, rfl⟩ := h
    refine ⟨l, ?_, rfl⟩
    induction h with
    | within h => exact .within h
    | stop h => exact .within (ih _ h)
    | more h _ ih' => exact .more h ih'

namespace Counts

/-- An execution of a part of a text is contained in an execution of the text. -/
private theorem exists_le_count {u : Alg S β} {q} (hu : t.Part ans p ⟨β, u⟩) (hl : u.Logs ans l none) :
    ∃ l', t.Logs ans l' none ∧ l.count (q, m) ≤ l'.count (p ++ q, m) := by
  induction p generalizing α with
  | nil =>
    have e : (⟨β, u⟩ : Σ β, Alg S β) = ⟨α, t⟩ := by cases t <;> exact hu
    cases e
    exact ⟨l, hl, le_rfl⟩
  | cons d p ih =>
    cases t <;> cases d <;> try exact hu.elim
    case bind.first =>
      obtain ⟨l', logs, le⟩ := ih hu
      exact ⟨_, .inl ⟨l', logs, rfl, rfl⟩, by simpa using le⟩
    case bind.rest =>
      obtain ⟨x, out, hu⟩ := hu
      obtain ⟨l', logs, le⟩ := ih hu
      obtain ⟨l₀, before⟩ := exists_logs.2 out
      exact ⟨_, .inr ⟨l₀, x, l', before, logs, rfl⟩, by simpa using le⟩
    case loop.body s₀ b =>
      obtain ⟨s', reach, hu⟩ := hu
      suffices ∃ l', LogRounds (fun s => (b s).Logs ans) s₀ l' none ∧
          l.count (q, m) ≤ l'.count (.body :: (p ++ q), m) by
        obtain ⟨l', rounds, le⟩ := this
        exact ⟨_, ⟨l', rounds, rfl⟩, le.trans (List.count_le_count_cons ..)⟩
      induction reach using Relation.ReflTransGen.head_induction_on with
      | refl =>
        obtain ⟨l', logs, le⟩ := ih hu
        exact ⟨_, .within logs, by simpa using le⟩
      | head out _ later =>
        obtain ⟨l₀, round⟩ := exists_logs.2 out
        obtain ⟨l', rounds, le⟩ := later
        exact ⟨_, .more round rounds, le.trans (by simp)⟩

/-- A bound for the whole text is a bound for each of its parts. -/
theorem part {u : Alg S β} {q} (h : t.Counts ans (p ++ q, m) n 0) (hu : t.Part ans p ⟨β, u⟩) :
    u.Counts ans (q, m) n 0 := fun l o hl => by
  obtain ⟨l', logs, le⟩ := exists_le_count (q := q) (m := m) hu hl.forget
  cases o <;> exact le.trans (h.le logs)

/-- If every round that is followed by another one has the entry `(p, m)`, these entries bound the rounds. -/
theorem again_of_body (h : (loop b s).Counts ans (.body :: p, m) n 0)
    (hb : ∀ s l s', (b s).Logs ans l (some (.inl s')) → (p, m) ∈ l) : (loop b s).Counts ans ([], .again) n 0 := by
  intro l o hl
  refine le_trans (Nat.add_le_add_right ?_ _) (h l o hl)
  obtain ⟨l, hl, rfl⟩ := hl
  rw [List.count_cons_of_ne (by simp), List.count_cons_of_ne (by simp)]
  clear h
  induction hl with
  | within => simp
  | stop => simp
  | more hl _ ih =>
    have := List.count_pos_iff.2 (hb _ _ _ hl)
    simp
    omega

/-- A loop with at most `n + 1` rounds in every execution, each of expected cost at most `r`. -/
theorem wp_loop {E : Fn S} {τ r : ℝ≥0∞} (h : (loop b s).Counts ans ([], .again) n 0) (hE : E.Good ans)
    (hr : ∀ s', Reach ans b s s' → (b s').wp E τ 0 ≤ r) : (loop b s).wp E τ 0 ≤ (n + 1) * (τ + r) := by
  let left s' := sInf {n | (loop b s').Counts ans ([], .again) n 0}
  have step {s₁ s₂ n} (h : (loop b s₁).Counts ans ([], .again) n 0) (o : (b s₁).Out ans (.inl s₂)) :
      0 < n ∧ (loop b s₂).Counts ans ([], .again) (n - 1) 0 := by
    obtain ⟨_, o⟩ := exists_logs.2 o
    have more {l o'} (hl : (loop b s₂).Logs ans l o') : l.count ([], .again) + 1 ≤ n := by
      obtain ⟨l, hl, rfl⟩ := hl
      simpa using h.le ⟨_, .more o hl, rfl⟩
    obtain ⟨_, hl⟩ := exists_none (ans := ans) (loop b s₂)
    exact ⟨(Nat.succ_pos _).trans_le (more hl), fun l o' hl => by have := more hl; cases o' <;> simp <;> omega⟩
  refine (wp_loop_measure hE (fun s' => Reach ans b s s' ∧ ∃ n, (loop b s').Counts ans ([], .again) n 0) left
    ⟨.refl, n, h⟩ (fun s₁ s₂ I o => ?_) fun s' I => hr s' I.1).trans (by gcongr; exact_mod_cast Nat.sInf_le h)
  have := step (Nat.sInf_mem I.2) o
  exact ⟨⟨I.1.tail o, _, this.2⟩, (Nat.sInf_le this.2).trans_lt (Nat.sub_one_lt this.1.ne')⟩

end Counts

/-- A loop that is executed at a position is entered in some log. -/
theorem Part.logs {p} {b' : σ → Alg S (σ ⊕ β)} (h : t.Part ans p ⟨β, loop b' s⟩) :
    ∃ l, t.Logs ans l none ∧ (p, .enter) ∈ l := by
  obtain ⟨_, first⟩ := exists_none (ans := ans) (b' s)
  obtain ⟨l, logs, le⟩ := Counts.exists_le_count (q := []) (m := .enter) h ⟨_, .within first, rfl⟩
  exact ⟨l, logs, List.count_pos_iff.1 (lt_of_lt_of_le (by simp) (le.trans_eq (by rw [List.append_nil])))⟩

end QL.Alg
