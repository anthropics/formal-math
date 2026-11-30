/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Run.Texts.Unroll
public import QL.Run.Long.Stack.Contents
public import QL.Run.Long.Credit.Queries

/-! # The costs of calls and of their answers -/

public section

open scoped ENNReal

namespace QL

open Tape

variable {S S' : Interface} {α ω : Type} {ans : AllowedAnswers S} {ans' : AllowedAnswers S'} {E : FnT S ω}
  {x y z c τ : ℝ≥0∞} {n K L : ℕ} {_ : Marking (ω → ℝ≥0∞)}

namespace Alg

variable {t : Alg (S ⊞ S') α} {h h' : ∀ q : S'.Query, Alg S (S'.Answer q)}

private theorem good_both [Marking (ω → ℝ≥0∞)] {F : FnT S ω} (hE : E.Good ans) (hF : F.Good ans)
    (sure : ∀ q, t.Asked (ans.add ans') (.inr q) → (h q).Sure ans (ans' q)) :
    (E.both fun q g m => ⨅ _ : t.Asked (ans.add ans') (.inr q), c + (h q).wp F τ g m).Good (ans.add ans') := by
  have handler := Fn.Good.of_ok (E := fun q g m => c + (h q).wp F τ g m) (ans := ans') fun q o _ _ _ e m =>
    (add_le_add_right (wp_le_add_apply hF (fun a ha => e a (sure q o a ha)) m) _).trans_eq (add_left_comm ..)
  exact ⟨fun | .inl q => hE.le q | .inr q => handler.le q⟩

/-- From valuations that speak of the calls that are made only, back to `answer`. -/
private theorem le_answer [Marking (ω → ℝ≥0∞)] (hE : E.Good ans)
    (sure : ∀ q, t.Asked (ans.add ans') (.inr q) → (h q).Sure ans (ans' q))
    (hx : x + c ≤ z) (hy : y ≤ z) (f m) :
    t.wp ((E.both fun q g m => ⨅ _ : t.Asked (ans.add ans') (.inr q), c + (h q).wp (E.price y) y g m).price x) x f m ≤
      (t.answer h).wp (E.price z) z f m := by
  rw [answer, wp_subst]
  refine wp_mono_fn_apply ((hE.price z).subst _) (le_self_add.trans hx) ?_ m
  rintro (q | q) o g m
  · exact add_le_add_left (le_self_add.trans hx) _
  · refine (add_le_add_right (iInf_le _ ((mono_of_asked (sure_answer sure)).2 _ o)) _).trans ?_
    refine le_trans ?_ (le_wp_tick_apply m)
    rw [← add_assoc]
    exact add_le_add hx (wp_price_mono_apply hE hy m)

variable [SigBig S] [SigBig S'] {size : α → ℕ}

/-- The caller pays for work of the handlers that is proportional to the lengths of the queries. -/
theorem Pays.wp_answer (ht : t.Pays (ans.add ans') K size) (hE : E.Good ans)
    (sure : ∀ q, t.Asked (ans.add ans') (.inr q) → (h q).Sure ans (ans' q))
    (le : ∀ q, t.Asked (ans.add ans') (.inr q) → ∀ g m,
      (h' q).wp (E.price x) x g m ≤ (SigBig.q q).length * x + (c + (h q).wp (E.price y) y g m))
    (hx : x + K * x + c ≤ z) (hy : y ≤ z) (f m) :
    (t.answer h').wp (E.price x) x f m ≤ K * x + (t.answer h).wp (E.price z) z f m := by
  have good := good_both (c := c) (τ := y) hE (hE.price y) sure
  have paid := (ht ω ‹_› _ x x f m good).trans (add_le_add_right (le_answer hE sure hx hy f m) _)
  rw [Alg.wp_answer]
  refine le_trans (wp_le_apply (c := 0) (good.byLength x x) le_rfl ?_
    (fun a _ m => le_add_self.trans le_add_self) m) ((zero_add _).trans_le paid)
  rintro (q | q) o g m
  · exact add_le_add_left le_self_add _
  · simp only [FnT.byLength, Fn.both, o, iInf_pos, add_assoc]
    exact add_le_add_right (le q o g m) _

theorem Pays.answer_asked (ht : t.Pays (ans.add ans') K size)
    (hh : ∀ q, t.Asked (ans.add ans') (.inr q) → (h q).Pays ans L fun _ => 0)
    (sure : ∀ q, t.Asked (ans.add ans') (.inr q) → (h q).Sure ans (ans' q)) : (t.answer h).Pays ans (K + L) size := by
  intro ω _ E x y f m hE
  have good := good_both (c := L * x) (τ := y + L * x) hE (hE.price (y + L * x)) sure
  have prices : y + K * x + L * x ≤ y + (K + L : ℕ) * x := le_of_eq (by push_cast; ring)
  have back := le_answer hE sure prices (y := y + L * x) (by gcongr; omega) f m
  have paid := (ht ω ‹_› _ x y f m good).trans (add_le_add (mul_le_mul_left (Nat.cast_le.2 (K.le_add_right L)) x) back)
  rw [Alg.wp_answer]
  refine le_trans (wp_mono_fn_apply (good.byLength x y) le_rfl ?_ m) paid
  rintro (q | q) o g m
  · exact le_rfl
  · simp only [FnT.byLength, Fn.both, o, iInf_pos, add_assoc]
    exact add_le_add_right (le_add_left (by simpa [add_assoc] using hh q o ω _ E x y g m hE)) _

theorem Pays.refines_answer {len : S'.Query → ℕ} (ht : t.Pays (ans.add ans') K size)
    (le : ∀ q, len q ≤ (SigBig.q q).length) (sure : ∀ q, t.Asked (ans.add ans') (.inr q) → (h q).Sure ans (ans' q)) :
    Refines ans (K + 2) (t.answer fun q => .after (len q) (h q)) (t.answer h) fun a => a := by
  intro _ _ _ x f m hE
  have prices : x + K * x + x ≤ (K + 2 : ℕ) * x := le_of_eq (by push_cast; ring)
  refine (ht.wp_answer hE sure (fun q _ g m => ?_) prices (le_add_self.trans prices) f m).trans (by gcongr; omega)
  rw [wp_after_apply, add_mul, one_mul, add_assoc]
  gcongr
  exact le q

theorem Asks.answer_fits [InterfaceCode S] [InterfaceCode S'] {M : ℕ∞} (ht : t.Asks (ans.add ans') (QueryFits K M))
    (sure : ∀ q, t.Asked (ans.add ans') (.inr q) → (h q).Sure ans (ans' q))
    (asks : ∀ q, t.Asked (ans.add ans') (.inr q) → (h q).Asks ans (QueryFits L M)) :
    (t.answer h).Asks ans (QueryFits (max K L) M) :=
  .answer_asked sure (fun _ o => ((ht _ o).mono (le_max_left ..)).imp_left (Nat.le_add_left ..).trans)
    fun q o => (asks q o).mono fun _ e => e.mono (le_max_right ..)

/-- The output is moved; `n` pays for the query. -/
theorem Pays.refines_handler {t : Alg S α} (ht : t.Pays ans K size) :
    Refines ans (K + 2) (.after n (t.bind fun a => .charge (n + size a) a)) (.after n t) fun a => a := by
  intro _ _ E x f m hE
  have moved a m : (Alg.charge (S := S) (n + size a) a).wp (E.price x) x f m ≤ (n + 1) * x + (size a * x + f a m) :=
    (wp_charge_apply ..).trans_le (le_of_eq (by push_cast; ring))
  have price : x + K * x ≤ (K + 2 : ℕ) * x := by
    rw [← one_add_mul]
    gcongr
    norm_cast
    omega
  have start : (n + 1) * x + (n + 1) * x + K * x ≤ (K + 2 : ℕ) * x + (n + 1) * ((K + 2 : ℕ) * x) := by
    push_cast
    calc _ = K * x + (n + 1) * (2 * x) := by ring
      _ ≤ _ := by gcongr <;> simp
  rw [wp_after_apply, wp_after_apply]
  refine (add_le_add_right (ht.spend hE (fun a _ => moved a) m) _).trans ?_
  rw [← add_assoc, ← add_assoc, ← add_assoc]
  exact add_le_add start (wp_price_mono_apply hE price m)

variable {Q : Type} {A : Q → Type} [Enc Q] [∀ q, Enc (A q)] {cor : AllowedAnswers (bigSig Q A)}

theorem Pays.callBig {ans : AllowedAnswers (S ⊞ bigSig Q A)} {q : Q} {m : A q → ℕ} (hq : 2 * leafCount q ≤ K * (n + 1))
    (ha : ∀ a : A q, ans (.inr q) a → leafCount a ≤ K * (m a + 1)) : (callBig n q m).Pays ans K leafCount := by
  intro ω _ E x y f μ hE
  have query : ((seg (enc q)).length : ℝ≥0∞) ≤ (n + 1) * K := by
    rw [length_seg, mul_comm _ (K : ℝ≥0∞)]
    exact_mod_cast hq
  have answer :
      E (.inr q) (fun a : A q => (Alg.charge (m a) a).wp (fun q g m => y + (SigBig.q q).length * x + E q g m) y
      fun a m => leafCount a * x + f a m) μ ≤
      0 + E (.inr q) (fun a : A q => (Alg.charge (m a) a).wp (E.price (y + K * x)) (y + K * x) f) μ := by
    refine hE.le_apply (.inr q) _ _ 0 (fun (a : A q) o μ => ?_) μ
    have short : (leafCount a : ℝ≥0∞) ≤ (m a + 1) * K := by rw [mul_comm]; exact_mod_cast ha a o
    rw [wp_charge_apply, wp_charge_apply, zero_add, mul_add, ← mul_assoc, add_assoc]
    gcongr
  have call := add_le_add (add_le_add_right (mul_le_mul_left query x) y) answer
  rw [Alg.callBig, wp_after_apply, wp_after_apply]
  refine le_add_left ((add_le_add_right call _).trans ?_)
  refine le_trans (le_of_eq ?_) (add_le_add_right (add_le_add_left (le_self_add (a := y)) _) _)
  ring_nf
  rfl

variable {body : ∀ q, Alg (S ⊞ bigSig Q A) (A q)} {ok : Q → Prop} {rank : Q → ℕ}
  (calls : ∀ q, ok q → ∀ q', (body q).Asked (ans.add cor) (.inr q') → ok q' ∧ rank q' < rank q)
  (sure : ∀ q, ok q → (body q).Sure (ans.add cor) (cor q))
include calls sure

variable (pays : ∀ q, ok q → (body q).Pays (ans.add cor) K leafCount)
include pays

theorem pays_unroll (k q) (h : ok q) (r : rank q < k) : (unroll body k q).Pays ans (k * K) fun _ => 0 := by
  induction k generalizing q with
  | zero => omega
  | succ k ih =>
    have lt q' (o : (body q).Asked (ans.add cor) (.inr q')) : rank q' < k := by have := (calls q h q' o).2; omega
    rw [Nat.succ_mul, add_comm]
    exact Pays.answer_asked (S' := bigSig Q A) ((pays q h).of_le fun _ _ => Nat.zero_le _)
      (fun q' o => ih q' (calls q h q' o).1 (lt q' o))
      fun q' o => ((Descends.of_calls calls sure).recurse (calls q h q' o).1 (lt q' o)).sure

private theorem wp_unroll_le (hE : E.Good ans) (k q) (h : ok q) (r : rank q < k) (f m) :
    (unroll (fun q => after (leafCount q) (body q)) k q).wp (E.price x) x f m ≤
      (leafCount q + 1) * x + ((k * (K + 1) : ℕ) * x +
      (unroll body k q).wp (E.price ((k * (K + 1) + 1 : ℕ) * x)) ((k * (K + 1) + 1 : ℕ) * x) f m) := by
  induction k generalizing q m with
  | zero => omega
  | succ k ih =>
    have lt q' (o : (body q).Asked (ans.add cor) (.inr q')) : rank q' < k := by have := (calls q h q' o).2; omega
    have prices : x + K * x + (x + (k * (K + 1) : ℕ) * x) ≤ ((k + 1) * (K + 1) + 1 : ℕ) * x :=
      le_of_eq (by push_cast; ring)
    refine (wp_after_apply (t := (body q).answer (S' := bigSig Q A) _) ..).trans_le (add_le_add_right ?_ _)
    refine ((pays q h).wp_answer (S' := bigSig Q A) (h' := unroll (fun q : Q => after (leafCount q) (body q)) k)
      (y := (k * (K + 1) + 1 : ℕ) * x) hE
      (fun q' o => ((Descends.of_calls calls sure).recurse (calls q h q' o).1 (lt q' o)).sure)
      (fun (q' : Q) o g m => (ih q' (calls q h q' o).1 (lt q' o) g m).trans ?_) prices (by gcongr; omega) f m).trans
      (add_le_add_left ?_ _)
    · have long : leafCount q' ≤ (seg (enc q')).length := size_le_length_seg _
      rw [add_mul, one_mul, add_assoc, add_assoc]
      exact add_le_add_left (mul_le_mul_left (Nat.cast_le.2 long) _) _
    · gcongr
      rw [Nat.succ_mul]
      omega

/-- At every level the caller pays for moving the query. -/
theorem refines_unroll (k q) (h : ok q) (r : rank q < k) :
    Refines ans (k * (K + 1) + 1) (unroll (fun q => after (leafCount q) (body q)) k q)
    (after (leafCount q) (unroll body k q))
      fun a => a := by
  intro ω _ E x f m hE
  refine (wp_unroll_le calls sure pays hE k q h r f m).trans ?_
  rw [wp_after_apply, add_left_comm]
  gcongr
  · omega
  · exact le_mul_of_one_le_left' (by exact_mod_cast Nat.le_add_left ..)

end Alg

end QL
