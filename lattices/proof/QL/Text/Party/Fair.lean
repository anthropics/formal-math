/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Party.Near
import QL.Prob.Pmf.Monad
import QL.Prob.Uniform.Coins

/-! # Parties that draw fair bits: random tapes and next-message functions -/

public section

namespace QL

namespace Cryptography.Process

variable {S : Interface} {α β σ : Type} {ans : AllowedAnswers S} {t : Process S α}

/-! ## Tapes and messages -/

open Classical in
/-- The party that takes its bits from the tape `r`. -/
@[expose] noncomputable def tape : Process S α → List Bool → Process S α
  | ret a, _ => ret a
  | ask q k, r => ask q fun a => (k a).tape r
  | @draw _ _ β μ k, r =>
    if h : Bool = β then (k (h ▸ r.headD false)).tape r.tail else (k μ.support_nonempty.some).tape r

open Classical in
/-- The query or the output after the exchanges `l`, the earliest first. -/
@[expose] noncomputable def after : Process S α → History S → S.Query ⊕ α
  | ret a, _ => .inr a
  | ask q _, [] => .inl q
  | ask q k, e :: l => if h : e.1 = q then (k (h ▸ e.2)).after l else .inl q
  | draw μ k, l => (k μ.support_nonempty.some).after l

/-- The next-message function: the tape `r`, the exchanges `l` (the latest first). -/
@[expose] noncomputable def msg (t : Process S α) (r : List Bool) (l : History S) : S.Query ⊕ α :=
  (t.tape r).after l.reverse

theorem tape_bool (μ : PMF Bool) (k : Bool → Process S α) (r : List Bool) :
    (draw μ k).tape r = (k (r.headD false)).tape r.tail := dite_eq_left rfl

private theorem follows_after {f : History S → S.Query ⊕ α}
    {r l} (h : ∀ l', f (l'.reverse ++ l) = (t.tape r).after l') :
    (t.tape r).Follows f l := by
  induction t generalizing r l with
  | ret a => exact .ret (h [])
  | ask q k ih => exact .ask (h []) fun a => ih a fun l' => by simpa [tape, after] using h (⟨q, a⟩ :: l')
  | draw μ k ih => rw [tape] at h ⊢; split at h <;> simp only [*, dite_true, dite_false] <;> exact ih _ h

theorem follows_msg (t : Process S α) (r : List Bool) : (t.tape r).Follows (t.msg r) [] := follows_after (by simp [msg])

theorem _root_.QL.Cryptography.Consistent.right {f : History S → S.Query ⊕ α} {l l'} (h : Consistent f (l ++ l')) :
    Consistent f l' := by
  induction l with
  | nil => exact h
  | cons e l ih => exact ih h.2

/-- A history that is consistent with the next-message function is one of the party. -/
theorem Follows.next {f : History S → S.Query ⊕ α} {l₀ l} (h : t.Follows f l₀) (hl : Consistent f (l.reverse ++ l₀)) :
    t.Next ⊤ l (f (l.reverse ++ l₀)) := by
  induction h generalizing l with
  | ret e =>
    rcases l with _ | ⟨y, l⟩
    · exact ⟨rfl, e⟩
    · rw [List.reverse_cons, List.append_assoc] at hl
      exact nomatch e.symm.trans hl.right.1
  | ask e _ ih =>
    rcases l with _ | ⟨⟨q, a⟩, l⟩
    · exact .inl ⟨rfl, e⟩
    · rw [List.reverse_cons, List.append_assoc] at hl ⊢
      obtain rfl := Sum.inl.inj (e.symm.trans hl.right.1)
      exact .inr ⟨a, l, trivial, rfl, ih a hl⟩

/-! ## Fair bits only -/

/-- As long as the answers lie in `ans`, the party draws fair bits only, and it draws or asks at most `n` times. -/
inductive Fair (ans : AllowedAnswers S) : ℕ → Process S α → Prop
  | ret {n a} : Fair ans n (.ret a)
  | coin {n f} : (∀ b : Bool, Fair ans n (f b)) → Fair ans (n + 1) (.draw fair f)
  | ask {n q f} : (∀ a, ans q a → Fair ans n (f a)) → Fair ans (n + 1) (.ask q f)

namespace Fair

variable {m n : ℕ}

theorem mono (h : t.Fair ans n) (e : n ≤ m) : t.Fair ans m := by
  induction h generalizing m with
  | ret => exact .ret
  | coin _ ih => obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < m by omega); exact .coin fun b => ih b (by omega)
  | ask _ ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < m by omega)
    exact .ask fun a ha => ih a ha (by omega)

theorem anti_asked {ans₁ : AllowedAnswers S} (h : t.Fair ans n) (e : ∀ q, t.Asked ans₁ q → ∀ a, ans₁ q a → ans q a) :
    t.Fair ans₁ n := by
  induction h with
  | ret => exact .ret
  | coin _ ih => exact .coin fun b => ih b fun q o => e q ⟨b, mem_support_fair b, o⟩
  | ask _ ih => exact .ask fun a ha => ih a (e _ (.inl rfl) a ha) fun q o => e q (.inr ⟨a, ha, o⟩)

theorem anti {ans₁ : AllowedAnswers S} (h : t.Fair ans n) (e : ∀ q a, ans₁ q a → ans q a) : t.Fair ans₁ n :=
  h.anti_asked fun q _ => e q

theorem bind {k : α → Process S β} (h : t.Fair ans n) (hk : ∀ a, t.CanReturn ans a → (k a).Fair ans m) :
    (t.bind k).Fair ans (n + m) := by
  induction h with
  | ret => exact (hk _ rfl).mono (by omega)
  | coin _ ih => exact (Fair.coin fun b => ih b fun a o => hk a ⟨b, mem_support_fair b, o⟩).mono (by omega)
  | ask _ ih => exact (Fair.ask fun b hb => ih b hb fun a o => hk a ⟨b, hb, o⟩).mono (by omega)

theorem mapM {f : α → Process S β} {l : List α} (h : ∀ x ∈ l, (f x).Fair ans m) :
    (l.mapM f).Fair ans (l.length * m) := by
  induction l with
  | nil => exact .ret
  | cons x l ih =>
    have rest := ih fun y hy => h y (.tail _ hy)
    rw [List.mapM_cons]
    exact ((h x (.head _)).bind fun _ _ => rest.bind (m := 0) fun _ _ => .ret).mono (by simp [add_mul, add_comm])

theorem callsOn (h : t.Fair ans n) : t.CallsOn ans n := by
  induction h with
  | ret => trivial
  | coin _ ih => exact fun b _ => (ih b).le (by omega)
  | ask _ ih => exact ⟨Nat.le_add_left .., ih⟩

protected theorem tape (h : t.Fair ans n) (r) : (t.tape r).Fair ans n := by
  induction h generalizing r with
  | ret => exact .ret
  | coin _ ih => exact tape_bool .. ▸ (ih ..).mono (Nat.le_succ _)
  | ask _ ih => exact .ask fun a ha => ih a ha r

theorem next_tape (h : t.Fair ans n) {r l x} (hx : (t.tape r).Next ans l x) : t.Next ans l x := by
  induction h generalizing r l with
  | ret => exact hx
  | coin _ ih => rw [tape_bool] at hx; exact ⟨_, mem_support_fair _, ih _ hx⟩
  | ask _ ih => exact hx.imp_right fun ⟨a, l, ha, e, hx⟩ => ⟨a, l, ha, e, ih a ha hx⟩

theorem asked_tape (h : t.Fair ans n) {r q} (o : (t.tape r).Asked ans q) : t.Asked ans q :=
  asked_iff_next.2 ((asked_iff_next.1 o).imp fun _ => h.next_tape)

theorem callsOn_tape (h : t.Fair ans n) (r) : (t.tape r).CallsOn ans n :=
  costsOn_iff_next.2 fun l q o => costsOn_iff_next.1 h.callsOn l q (h.next_tape o)

private theorem run_tape (h : t.Fair ans n) {N} (hN : n ≤ N) {g : ∀ q, σ → PMF (S.Answer q × σ)} {s}
    (w : t.Within ans g s) : ((coins N).bind fun r => (t.tape r).run g s) = t.run g s := by
  induction h generalizing N s with
  | ret => exact PMF.bind_const ..
  | coin _ ih =>
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < N by omega)
    simp only [coins, PMF.bind_bind, PMF.bind_map, Function.comp_def, tape_bool, List.headD_cons, List.tail_cons]
    exact congrArg _ (funext fun b => ih b (by omega) (w b (mem_support_fair _)))
  | ask _ ih =>
    exact (PMF.bind_comm ..).trans (PMF.bind_congr_support fun r hr => ih _ (w r hr).1 (by omega) (w r hr).2)

/-- A long enough tape is drawn at the beginning. -/
theorem near_tape (h : t.Fair ans n) (hm : n ≤ m) : Near ans 0 (.draw (coins m) t.tape) t :=
  ⟨fun _ _ ⟨_, _, o⟩ => h.next_tape o, fun _ _ _ w =>
    (congrArg (PMF.totalVariation · _) (h.run_tape hm w)).trans_le (PMF.tv_self _).le⟩

end Fair

end Cryptography.Process

end QL
