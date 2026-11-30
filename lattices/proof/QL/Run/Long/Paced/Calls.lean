/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Long.Paced.Basic
public import QL.Text.Alg.Memory.Array.Basic

/-! # Long data: calls, answers and recursion in texts without costs -/

public section

namespace QL.Paced

open QL.BinaryTree Alg Tape

variable {Γ : Ctx} {V : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} {T : Γ.ι → ℕ} {S : Γ.ι → Interface}
  [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] {β : Γ.ι → Type} [∀ i, Enc (β i)]
  {ans : ∀ i, AllowedAnswers (S i)} {t : ∀ i, Alg (S i) (β i)}

variable {S' : Γ.ι → Interface} [∀ i, InterfaceCode (S' i)] [∀ i, SigBig (S' i)] {ans' : ∀ i, AllowedAnswers (S' i)}
  {D c : Γ.ι → ℕ}

theorem inl {ans : ∀ i, AllowedAnswers (S i ⊞ S' i)} (h : Paced Γ V T M (fun i q => ans i (.inl q)) t) :
    Paced Γ V T M ans fun i => (t i).inl :=
  have ⟨_, _, big, time, costed⟩ := h
  ⟨_, _, big.inl, time, fun i => (costed i).inl⟩

theorem inr {ans : ∀ i, AllowedAnswers (S' i ⊞ S i)} (h : Paced Γ V T M (fun i q => ans i (.inr q)) t) :
    Paced Γ V T M ans fun i => (t i).inr :=
  have ⟨_, _, big, time, costed⟩ := h
  ⟨_, _, big.inr, time, fun i => (costed i).inr⟩

/-- Calls with short queries and answers are answered by texts on long data, which do not see the long objects; the
answer to `q` takes the time `d i q`. -/
theorem answer {t : ∀ i, Alg (S i ⊞ S' i) (β i)} {h : ∀ i, ∀ q : (S' i).Query, Alg (S i) ((S' i).Answer q)}
    (d : ∀ i, (S' i).Query → ℕ) (ht : Paced Γ V T M (fun i => (ans i).add (ans' i)) t)
    (hh : Paced (Γ.query S' fun i q => (t i).Asked ((ans i).add (ans' i)) (.inr q)) (fun _ => []) (fun p => d p.1 p.2.1)
      (fun p => M p.1) (fun p => ans p.1) fun p => h p.1 p.2.1)
    (short : ∀ i q, (t i).Asked ((ans i).add (ans' i)) (.inr q) → SigBig.Small q)
    (small : Small (Γ.query S' fun i q => (t i).Asked ((ans i).add (ans' i)) (.inr q)) (fun p => (S' p.1).Answer p.2.1)
      fun p => ans' p.1 p.2.1)
    (sure : ∀ i q, (t i).Asked ((ans i).add (ans' i)) (.inr q) → (h i q).Sure (ans i) (ans' i q))
    (total : ∀ i, (t i).total ((ans i).add (ans' i)) (Sum.elim (fun _ => 0) fun q => d i q + 1) ≤ c i)
    (hT : Fit Γ (fun i => T i) c) : Paced Γ V T M ans fun i => (t i).answer (h i) := by
  obtain ⟨u, n, big, time, costed⟩ := ht
  obtain ⟨A, hA, asks⟩ := big.asks
  have queries : Small Γ (fun i => (S' i).Query) fun i q => (t i).Asked ((ans i).add (ans' i)) (.inr q) :=
    .of_le hA fun i q o => le_trans (Nat.le_add_left ..) (asks i _ ((costed i).mimics.asked.2 o)).1
  obtain ⟨k, K, big', hK, costed'⟩ := of_ext (β := fun i q => (S' i).Answer q) (f := h) (D := d) hh queries
  have asked i q (o : (u i).Asked ((ans i).add (ans' i)) (.inr q)) := (costed i).mimics.asked.1 o
  have seen := Ctx.Le.refl.ext.cut (Δ := Γ.query S' fun i q => (u i).Asked ((ans i).add (ans' i)) (.inr q))
    (P := fun i q => (t i).Asked ((ans i).add (ans' i)) (.inr q)) .var fun p => asked _ _ p.2.2
  exact ⟨_, _, big.answer (h := k) (big'.le seen) (fun i q o => short i q (asked i q o)) (small.le seen)
    fun i q o => (costed' i q (asked i q o)).mimics.sure (sure i q (asked i q o)), time.add (hT.mul hK),
    fun i => (costed i).answer (sure i) (costed' i) (total_scale (total i))⟩

section
variable {t : ∀ i, Alg (S' i) (β i)} {h : ∀ i, ∀ q : (S' i).Query, Alg (S i) ((S' i).Answer q)}

/-- All calls of a text with at most `c` events are answered by texts on long data, each in the time `D`. -/
private theorem subst_of_events (ht : Paced Γ V T M ans' t)
    (hh : Paced (Γ.query S' fun i => (t i).Asked (ans' i)) (fun _ => []) (fun p => D p.1) (fun p => M p.1)
      (fun p => ans p.1) fun p => h p.1 p.2.1)
    (short : ∀ i, (t i).Asks (ans' i) SigBig.Small)
    (small : Small (Γ.query S' fun i => (t i).Asked (ans' i)) (fun p => (S' p.1).Answer p.2.1) fun p => ans' p.1 p.2.1)
    (sure : ∀ i q, (t i).Asked (ans' i) q → (h i q).Sure (ans i) (ans' i q))
    (events : ∀ i, (t i).events (.on (ans' i)) ≤ c i) (hT : Fit Γ (fun i => T i) fun i => (D i + 1) * c i) :
    Paced Γ V T M ans fun i => (t i).subst (h i) := by
  have asked i q (o : (t i).inr.Asked ((ans i).add (ans' i)) (.inr q)) : (t i).Asked (ans' i) q := by
    obtain ⟨_, o, ⟨⟩⟩ := asked_subst o
    exact o
  have seen := Ctx.Le.refl.ext.cut (Δ := Γ.query S' fun i q => (t i).inr.Asked ((ans i).add (ans' i)) (.inr q))
    (P := fun i => (t i).Asked (ans' i)) .var fun p => asked _ _ p.2.2
  have answered := answer (fun i _ => D i) ht.inr (hh.le seen) (fun i q o => short i q (asked i q o)) (small.le seen)
    (fun i q o => sure i q (asked i q o))
    (fun i => total_le_of_events (by rintro (_ | _) - <;> simp) ((wp_inr _).trans_le (events i))) hT
  simp only [Alg.answer, Alg.inr, subst_subst] at answered
  refine answered.mimic_le (fun i => Alike.refl.subst (sure i) fun _ _ => .tick) fun i => ?_
  simp only [Alg.events, wp_subst]
  exact wp_mono_fn ((good_on ..).subst _) le_rfl fun q _ f =>
    le_add_self.trans (le_wp_tick (f := fun _ => (h i q).wp _ 1 f))

/-- All calls of a text on short data are answered by texts on long data, each in the time `D`. -/
theorem subst (ht : Brisk Γ ans' t)
    (hh : Paced (Γ.query S' fun i => (t i).Asked (ans' i)) (fun _ => []) (fun p => D p.1) (fun p => M p.1)
      (fun p => ans p.1) fun p => h p.1 p.2.1)
    (short : ∀ i, (t i).Asks (ans' i) SigBig.Small)
    (small : Small (Γ.query S' fun i => (t i).Asked (ans' i)) (fun p => (S' p.1).Answer p.2.1) fun p => ans' p.1 p.2.1)
    (sure : ∀ i q, (t i).Asked (ans' i) q → (h i q).Sure (ans i) (ans' i q)) (hT : Fit Γ (fun i => T i) D) :
    Paced Γ V T M ans fun i => (t i).subst (h i) :=
  have ⟨_, hE, events⟩ := ht.events
  (feas ht short).subst_of_events hh short small sure events (hT.succ.mul_right hE)

/-- The calls of a text on long data have short queries and answers, and are carried out in polynomial time. -/
theorem subst_short (ht : Paced Γ V T M ans' t)
    (hh : Paced (Γ.query S' fun i => (t i).Asked (ans' i)) (fun _ => []) (fun _ => 0) (fun p => M p.1)
      (fun p => ans p.1) fun p => h p.1 p.2.1)
    (short : ∀ i (q : (S' i).Query), SigBig.Small q)
    (small : Small (Γ.query S' fun i => (t i).Asked (ans' i)) (fun p => (S' p.1).Answer p.2.1) fun p => ans' p.1 p.2.1)
    (sure : ∀ i q, (t i).Asked (ans' i) q → (h i q).Sure (ans i) (ans' i q)) :
    Paced Γ V T M ans fun i => (t i).subst (h i) :=
  have ⟨_, hE, events⟩ := ht.events
  ht.subst_of_events (D := 0) hh (fun i q _ => short i q) small sure events (hE.of_le fun _ => (one_mul _).le)

end

variable {Q : Γ.ι → Type} {A : ∀ i, Q i → Type} [∀ i, Enc (Q i)] [∀ i q, Enc (A i q)]
  {cor : ∀ i, AllowedAnswers (bigSig (Q i) (A i))}

/-- A call with a long query and a long answer; `T` pays for writing and reading them. -/
theorem call {ans : ∀ i, AllowedAnswers (S i ⊞ bigSig (Q i) (A i))} {q : ∀ i, Q i} (hq : Lng Γ V T M q)
    (time : FitAll Γ (fun i => T i) (fun i => A i (q i)) fun i a => ans i (.inr (q i)) a)
    (room : FitAll Γ M (fun i => A i (q i)) fun i a => ans i (.inr (q i)) a) :
    Paced Γ V T M (β := fun i => A i (q i)) ans fun i => ask (S := S i ⊞ bigSig (Q i) (A i)) (.inr (q i)) := by
  obtain ⟨K, hK, le⟩ := time
  refine ⟨_, _, .call (m := fun i _ => T i) hq ⟨K, hK, fun i a o => Nat.cast_le.1 ((le i a o).trans_eq (by simp))⟩ room,
    Fit.refl.succ.add ((Fit.const 1).add Fit.refl.succ), fun i => .after _ ?_⟩
  let call := ask (S := S i ⊞ bigSig (Q i) (A i)) (.inr (q i))
  have asked : Costed (ans i) call call 1 := .refl ((events_ask ..).trans_eq Nat.cast_one.symm)
  exact (asked.bind fun _ _ => .charge (T i)).same .refl Same.bind_pure.symm

/-- Recursion of depth at most `D`. The body takes the time `τ i q`, its calls go to arguments of smaller rank, and
their weights add up to less than `w i q - τ i q`. Each level takes the memory `M`. -/
theorem fix {body : ∀ i q, Alg (S i ⊞ bigSig (Q i) (A i)) (A i q)} {ok : ∀ i, Q i → Prop} (rank w τ : ∀ i, Q i → ℕ)
    (hD : PBd Γ D) (le : ∀ i q, ok i q → rank i q < D i)
    (hb : Paced (Γ.hid Q ok) (fun p => [enc p.2.1.val]) (fun p => τ p.1 p.2.1.val) (fun p => M p.1)
      (fun p => (ans p.1).add (cor p.1)) fun p => body p.1 p.2.1.val)
    (calls : ∀ i q, ok i q → ∀ q', (body i q).Asked ((ans i).add (cor i)) (.inr q') → ok i q' ∧ rank i q' < rank i q)
    (sure : ∀ i q, ok i q → (body i q).Sure ((ans i).add (cor i)) (cor i q))
    (total : ∀ i q, ok i q → τ i q + 1 + (body i q).total ((ans i).add (cor i)) (Sum.elim (fun _ => 0) (w i)) ≤ w i q) :
    Paced (Γ.hid Q ok) (fun p => [enc p.2.1.val]) (fun p => w p.1 p.2.1.val) (fun p => M p.1) (fun p => ans p.1)
      fun p => unroll (body p.1) (D p.1) p.2.1.val := by
  obtain ⟨k, K, big, hK, costed⟩ := of_hid (ans := fun i => (ans i).add (cor i)) (β := A) (f := body) (D := τ) hb
  exact ⟨_, _, .fix (body := k) rank hD le big (fun i q h q' o => calls i q h q' ((costed i q h).mimics.asked.1 o))
    fun i q h => (costed i q h).mimics.sure (sure i q h), Fit.refl.mul hK.weaken,
    fun p => .recurse (costed p.1) (calls p.1) (sure p.1) (total p.1) _ _ p.2.2 (le _ _ p.2.2)⟩

end QL.Paced
