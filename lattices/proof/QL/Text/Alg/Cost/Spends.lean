/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Cost.Total
public import QL.Text.Alg.Cost.Rounds
import QL.Comb.Iterate
public import QL.Num.Extended
public import QL.Text.Alg.Cost.Reading

/-! # Output, queries and cost of a text, in one judgment

A text is gone through once. Prices and costs lie in a semiring `B` and are read in `ℝ≥0∞` by its homomorphisms:
`ℝ≥0∞` itself, `ℕ` for counts (`Costs`, the case of the worst answers), `ℕ × ℕ` for two counts (`Meets`).
The rules for loops over intervals and for lists of outputs are in the folder Loops. -/

public section

open scoped ENNReal

namespace QL

variable {S S' : Interface} {α β γ σ B : Type}

namespace Alg

open Laws.Within (good)

variable [CommSemiring B]

/-- With answers in `ans` the output satisfies `P` and the queries lie in `ok`. If the answers have laws in `L`, the
call `q` has the price `p q` and a round of a loop the price `τ`, then the expected cost is at most `r`, however
these are read as numbers. -/
structure Spends (ans : AllowedAnswers S) (ok : S.Query → Prop) (L : Laws S) (p : S.Query → B) (τ : B) (t : Alg S α)
    (r : B) (P : α → Prop) : Prop extends Abides ans ok t P where
  reading [L.Within ans] {ι : B →+* ℝ≥0∞} : t.wp (L.fn fun q => ι (p q)) (ι τ) 0 ≤ ι r

/-- The case of all oracles with answers in `ans`: in every execution the prices add up to at most `r`. -/
abbrev Costs (ans : AllowedAnswers S) (ok : S.Query → Prop) (p : S.Query → ℕ) (τ : ℕ) (t : Alg S α) (r : ℕ)
    (P : α → Prop) : Prop := Spends ans ok (.on ans) p τ t r P

/-- The number of rounds is a bound for itself; in `ℕ` it is written without a cast. -/
macro "count_rounds" : tactic =>
  `(tactic| first | (simp only [Nat.cast_id]; exact le_rfl) | exact le_rfl | simp)

namespace Spends

variable {ans ans' : AllowedAnswers S} {ok ok' : S.Query → Prop} {L : Laws S} {p : S.Query → B} {τ r r' N : B}
  {t t' : Alg S α} {k : α → Alg S β} {P P' : α → Prop} {R : β → Prop} {a : α} {b : σ → Alg S (σ ⊕ α)} {s : σ}
  {l : List β}

theorem cost [Algebra B ℝ≥0∞] [L.Within ans] (h : Spends ans ok L p τ t r P) :
    t.wp (L.fn fun q => algebraMap B _ (p q)) (algebraMap B _ τ) 0 ≤ algebraMap B _ r := h.reading

/-- Numbers have one reading. -/
theorem of_wp [Algebra B ℝ≥0∞] [Subsingleton (B →+* ℝ≥0∞)] (h : Abides ans ok t P)
    (cost : ∀ [L.Within ans], t.wp (L.fn fun q => algebraMap B _ (p q)) (algebraMap B _ τ) 0 ≤ algebraMap B _ r) :
    Spends ans ok L p τ t r P := ⟨h, @fun _ ι => Subsingleton.elim (algebraMap B _) ι ▸ cost⟩

/-- Prices and costs are translated. -/
theorem along {B' : Type} [CommSemiring B'] (h : Spends ans ok L p τ t r P) (φ : B →+* B') :
    Spends ans ok L (fun q => φ (p q)) (φ τ) t (φ r) P := ⟨h.toAbides, h.reading (ι := .comp _ φ)⟩

/-! ## Rules that keep the cost -/

theorem imp (h : Spends ans ok L p τ t r P) (hP : ∀ a, P a → P' a) : Spends ans ok L p τ t r P' :=
  ⟨h.toAbides.imp hP, h.reading⟩

theorem weaken (h : Spends ans ok L p τ t r P) (h' : ∀ q, ok q → ok' q) : Spends ans ok' L p τ t r P :=
  ⟨h.toAbides.weaken h', h.reading⟩

theorem and (h : Spends ans ok L p τ t r P) (h' : Sure ans t P') : Spends ans ok L p τ t r fun a => P a ∧ P' a :=
  ⟨h.toAbides.and h', h.reading⟩

theorem and_asks (h : Spends ans ok L p τ t r P) (h' : Asks ans t ok') :
    Spends ans (fun q => ok q ∧ ok' q) L p τ t r P := ⟨⟨h.sure, h.asks.and h'⟩, h.reading⟩

/-- What holds of the worst answers holds of all laws, also if there are fewer answers. -/
theorem of_worst (h : Spends ans ok (.on ans) p τ t r P) (le : ∀ q a, ans' q a → ans q a := by exact fun _ _ => id) :
    Spends ans' ok L p τ t r P :=
  ⟨h.toAbides.anti le, fun [within : L.Within ans'] => le_trans
    (wp_le_wp_on fun q a o => le q a (within.le q a o)) h.reading⟩

/-- Nothing is claimed of the cost. -/
theorem of_abides {p τ} (h : Abides ans ok t P) : Spends ans ok L p τ t (⊤ : ℝ≥0∞) P := of_wp h le_top

/-- Nothing has a price. -/
theorem free (h : Abides ans ok t P) : Spends ans ok L (0 : S.Query → B) 0 t r P :=
  ⟨h, by simp [← Pi.zero_def, wp_zero]⟩

/-- So a rule for `Spends` gives the rule for `Abides`. -/
theorem _root_.QL.Alg.Abides.spends (h : Abides ans ok t P) : Costs ans ok 0 0 t 0 P := free h

/-- Nothing is claimed but the cost. -/
theorem of_cost {p τ} {r : ℝ≥0∞} (h : t.wp (L.fn p) τ 0 ≤ r) : Spends ans ⊤ L p τ t r (t.Out ans) :=
  of_wp (.of_asks fun _ _ => trivial) h

theorem pure (h : P a) : Spends ans ok L p τ (.pure a) r P := ⟨.pure h, zero_le⟩

/-- A printed line costs nothing. -/
theorem step [Enc α] {l} (h : P a) : Spends ans ok L p τ (.step l a) r P := ⟨.step h, zero_le⟩

theorem step_bind [Enc α] {l} (h : Spends ans ok L p τ (k a) r R) : Spends ans ok L p τ ((Alg.step l a).bind k) r R :=
  ⟨.step_bind h.toAbides, h.reading⟩

theorem pure_bind (h : Spends ans ok L p τ (k a) r R) : Spends ans ok L p τ ((Alg.pure a).bind k) r R :=
  ⟨(Abides.pure (P := (· = a)) rfl).bind fun _ e => e ▸ h.toAbides, h.reading⟩

theorem assoc {k' : β → Alg S γ} {R : γ → Prop} (h : Spends ans ok L p τ (t.bind fun a => (k a).bind k') r R) :
    Spends ans ok L p τ ((t.bind k).bind k') r R :=
  ⟨⟨fun z ⟨y, ⟨x, o, o'⟩, o''⟩ => h.sure z ⟨x, o, y, o', o''⟩, fun q asked => h.asks q <| by
    obtain (first | ⟨x, o, second⟩) | ⟨y, ⟨x, o, o'⟩, third⟩ := asked
    exacts [.inl first, .inr ⟨x, o, .inl second⟩, .inr ⟨x, o, .inr ⟨y, o', third⟩⟩]⟩, h.reading⟩

theorem call {q} (hq : ok q) : Spends ans ok L p τ (.ask q) (p q) (ans q) := ⟨.call hq, wp_ask_le ..⟩

theorem map {f : α → β} (h : Spends ans ok L p τ t r P) (h' : ∀ a, P a → R (f a)) :
    Spends ans ok L p τ (t.bind fun a => .pure (f a)) r R := ⟨h.toAbides.map h', h.reading⟩

theorem tick (h : Spends ans ok L p τ t r P) : Spends ans ok L p τ (Alg.tick.bind fun _ => t) (r + τ) P :=
  ⟨.tick_bind h.toAbides, by intro _ _; grw [wp_bind, wp_tick, h.reading, map_add, add_comm]⟩

theorem dite {c : Prop} [Decidable c] {t : c → Alg S α} {t' : ¬c → Alg S α} (h : ∀ x, Spends ans ok L p τ (t x) r P)
    (h' : ∀ x, Spends ans ok L p τ (t' x) r P) : Spends ans ok L p τ (dite c t t') r P := by
  split
  exacts [h _, h' _]

theorem ite {c : Prop} [Decidable c] (h : c → Spends ans ok L p τ t r P) (h' : ¬c → Spends ans ok L p τ t' r P) :
    Spends ans ok L p τ (if c then t else t') r P := dite h h'

theorem whether {line} {c : Prop} (h : c → Spends ans ok L p τ t r P) (h' : ¬c → Spends ans ok L p τ t' r P) :
    Spends ans ok L p τ (whether line c t t') r P := .step_bind (by by_cases c <;> simp [*])

theorem inl {ans : AllowedAnswers (S ⊞ S')} {ok L} {p : (S ⊞ S').Query → B}
    (h : Spends (fun q => ans (.inl q)) (fun q => ok (.inl q)) (fun q => L (.inl q)) (fun q => p (.inl q)) τ t r P) :
    Spends ans ok L p τ t.inl r P :=
  ⟨h.toAbides.inl, fun [within : L.Within ans] => (wp_inl _).trans_le (@h.reading ⟨fun q => within.le (.inl q)⟩ _)⟩

theorem inr {ans : AllowedAnswers (S' ⊞ S)} {ok L} {p : (S' ⊞ S).Query → B}
    (h : Spends (fun q => ans (.inr q)) (fun q => ok (.inr q)) (fun q => L (.inr q)) (fun q => p (.inr q)) τ t r P) :
    Spends ans ok L p τ t.inr r P :=
  ⟨h.toAbides.inr, fun [within : L.Within ans] => (wp_inr _).trans_le (@h.reading ⟨fun q => within.le (.inr q)⟩ _)⟩

/-- If rounds are not counted, a text that makes no call costs nothing. -/
theorem of_silent (h : Abides ans (fun _ => False) t P) : Spends ans ok L p 0 t r P :=
  ⟨h.weaken nofun, fun [within : L.Within ans] => (wp_le_mul_events (c := 0) (map_zero _).le
    fun q asked => (h.asks q (asked.mono within.le)).elim).trans (by simp)⟩

/-! ## Costs add up -/

theorem bind (h : Spends ans ok L p τ t r P) (h' : ∀ a, P a → Spends ans ok L p τ (k a) r' R) :
    Spends ans ok L p τ (t.bind k) (r + r') R :=
  ⟨h.toAbides.bind fun a ha => (h' a ha).toAbides,
    (wp_bind_le (good _) h.reading fun a o => (h' a (h.sure a o)).reading).trans_eq (map_add ..).symm⟩

/-- The first part has one possible output. -/
theorem bind_eq (h : Spends ans ok L p τ t r (· = a)) (h' : Spends ans ok L p τ (k a) r' R) :
    Spends ans ok L p τ (t.bind k) (r + r') R := h.bind fun _ e => e ▸ h'

/-- The first part costs nothing. -/
theorem first (h : Spends ans ok L p τ t 0 P) (h' : ∀ a, P a → Spends ans ok L p τ (k a) r R) :
    Spends ans ok L p τ (t.bind k) r R := zero_add r ▸ h.bind h'

/-- The second part costs nothing. -/
theorem finish (h : Spends ans ok L p τ t r P) (h' : ∀ a, P a → Spends ans ok L p τ (k a) 0 R) :
    Spends ans ok L p τ (t.bind k) r R := add_zero r ▸ h.bind h'

theorem andThen {t : Alg S (Option α)} {k : α → Alg S (Option β)} (h : Spends ans ok L p τ t r fun o => ∀ a ∈ o, P a)
    (h' : ∀ a, P a → Spends ans ok L p τ (k a) r' fun o => ∀ b ∈ o, R b) :
    Spends ans ok L p τ (t.andThen k) (r + r') fun o => ∀ b ∈ o, R b :=
  h.bind fun | none, _ => .pure nofun | some a, p => h' a (p a rfl)

/-- The first round of a loop, and the rounds that follow it. -/
theorem unroll (h : Spends ans ok L p τ (b s) r (Sum.elim (fun s' => Spends ans ok L p τ (.loop b s') r' P) P)) :
    Spends ans ok L p τ (.loop b s) (r + r' + τ) P := by
  refine ⟨.unroll (h.toAbides.imp fun | .inl _ => toAbides | .inr _ => id), ?_⟩
  intro _ ι
  grw [wp_loop_eq (good (ans := ans) _), wp_le_add (c := ι r') (g := 0) (good (ans := ans) _), h.reading]
  · exact le_of_eq (by simp only [map_add]; ring)
  rintro (s' | a) out
  exacts [(h.sure _ out).reading.trans le_self_add, zero_le]

/-- The calls are answered by texts whose costs are within the prices `T`. -/
theorem subst {ans' : AllowedAnswers S'} {ok'} {t : Alg S' α} {T} {g : ∀ q, Alg S (S'.Answer q)}
    (h : Spends ans' ok' (.on ans') T τ t r P) (hg : ∀ q, ok' q → Spends ans ok L p τ (g q) (T q) (ans' q)) :
    Spends ans ok L p τ (t.subst g) r P :=
  have asked q (o : t.Asked ans' q) := hg q (h.asks q o)
  ⟨h.toAbides.subst fun q hq => (hg q hq).toAbides,
    (wp_subst_le_on (good _) (fun q o => (asked q o).sure) (fun q o => (asked q o).reading) 0).trans h.reading⟩

section Answer

variable {t : Alg (S ⊞ S') α} {ans' : AllowedAnswers S'} {ok' : S'.Query → Prop} {T : S'.Query → B}
  {g : ∀ q : S'.Query, Alg S (S'.Answer q)}

/-- The calls of the second kind are answered by texts that cost `T` and one round. -/
theorem answer (h : Spends (ans.add ans') (Sum.elim ok ok') (.on (ans.add ans')) (Sum.elim p (T · + τ)) τ t r P)
    (hg : ∀ q, ok' q → Spends ans ok L p τ (g q) (T q) (ans' q)) : Spends ans ok L p τ (t.answer g) r P :=
  h.subst fun | .inl _ => call | .inr q => fun o => (hg q o).tick

/-- The calls of the body to itself go down in rank, and `T` solves the recurrence for the cost. -/
theorem recurse {body : ∀ q, Alg (S ⊞ S') (S'.Answer q)} {rank : S'.Query → ℕ}
    (h : ∀ q, ok' q → Spends (ans.add ans') (Sum.elim ok fun q' => ok' q' ∧ rank q' < rank q) (.on (ans.add ans'))
      (Sum.elim p (T · + τ)) τ (body q) (T q) (ans' q)) {k q} (hq : ok' q) (deep : rank q < k) :
    Spends ans ok L p τ (recurse S' body k q) (T q) (ans' q) :=
  depth_induction (P := fun k q => Spends ans ok L p τ (.recurse S' body k q) (T q) (ans' q))
    (fun _ q hq ih => (h q hq).answer fun q' hq' => ih q' hq'.1 hq'.2) hq deep

end Answer

/-- The cost at prices that are at most `x` times as high. -/
theorem wp_le [L.Within ans] (h : Spends ans ok L p τ t r P) (ι : B →+* ℝ≥0∞) {p' : S.Query → ℝ≥0∞} {τ' x : ℝ≥0∞}
    (hp : ∀ q, ok q → p' q ≤ ι (p q) * x) (hτ : τ' ≤ ι τ * x) : t.wp (L.fn p') τ' 0 ≤ ι r * x :=
  calc t.wp (L.fn p') τ' 0 ≤ x * t.wp (L.fn fun q => ι (p q)) (ι τ) 0 :=
        wp_price_le_mul (hτ.trans_eq (mul_comm ..)) fun q asked =>
          (hp q (h.asks q (asked.mono Laws.Within.le))).trans_eq (mul_comm ..)
    _ ≤ ι r * x := by grw [h.reading, mul_comm]

/-- Attempts that fail with probability at most `1/2` are made at most twice in expectation. -/
theorem retry {t : Alg S (Option α)} (h : Spends ans ok L p τ t r fun o => o.elim True P)
    (half : t.prob L (· = none) ≤ 2⁻¹) : Spends ans ok L p τ (.retry t) (2 * (r + τ)) P := by
  refine ⟨h.toAbides.retry, @fun _ ι =>
    (wp_retry_le_of_prob (y := 0) h.reading half ?_ fun _ _ => le_rfl).trans_eq (add_zero _)⟩
  rw [map_mul, map_ofNat, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul, two_mul,
    map_add, add_comm (ι r)]

/-! ## Comparison of costs; loops -/

variable [PartialOrder B] [CanonicallyOrderedAdd B]

private theorem cast_le {ι : B →+* ℝ≥0∞} (h : r ≤ r') : ι r ≤ ι r' := by
  obtain ⟨_, rfl⟩ := exists_add_of_le h
  exact le_self_add.trans_eq (map_add ..).symm

theorem mono (h : Spends ans ok L p τ t r P) (hr : r ≤ r') (hP : ∀ a, P a → P' a) : Spends ans ok L p τ t r' P' :=
  ⟨h.toAbides.imp hP, h.reading.trans (cast_le hr)⟩

theorem le (h : Spends ans ok L p τ t r P) (hr : r ≤ r') : Spends ans ok L p τ t r' P := h.mono hr fun _ => id

/-- The prices of the admissible queries and of the rounds are multiplied by `x` at most. -/
theorem scale {p' : S.Query → B} {τ' x : B} (h : Spends ans ok L p τ t r P) (hp : ∀ q, ok q → p' q ≤ p q * x)
    (hτ : τ' ≤ τ * x) : Spends ans ok L p' τ' t (r * x) P :=
  ⟨h.toAbides, (h.wp_le _ (fun q hq => (cast_le (hp q hq)).trans_eq (map_mul ..))
    ((cast_le hτ).trans_eq (map_mul ..))).trans_eq (map_mul ..).symm⟩

/-- At most `r` calls, each answered by a text that costs at most `x`. -/
theorem subst_mul {ans' : AllowedAnswers S'} {ok'} {t : Alg S' α} {x : B} {g : ∀ q, Alg S (S'.Answer q)}
    (h : Spends ans' ok' (.on ans') 1 0 t r P) (hg : ∀ q, ok' q → Spends ans ok L p 0 (g q) x (ans' q)) :
    Spends ans ok L p 0 (t.subst g) (r * x) P :=
  (h.scale (p' := fun _ => x) (fun _ _ => (one_mul x).ge) zero_le).subst hg

/-- A loop with an invariant `I` and a bound `Φ` for the cost that remains. -/
theorem loop (I : σ → Prop) (Φ : σ → B) (h₀ : I s)
    (h : ∀ s, I s → ∃ c, c + τ ≤ Φ s ∧
      Spends ans ok L p τ (b s) c (Sum.elim (fun s' => I s' ∧ c + τ + Φ s' ≤ Φ s) P)) :
    Spends ans ok L p τ (.loop b s) (Φ s) P := by
  have round (s) (i : I s) : Abides ans ok (b s) (Sum.elim I P) :=
    have ⟨_, _, r⟩ := h s i
    r.toAbides.imp fun | .inl _ => And.left | .inr _ => id
  refine ⟨.loop I h₀ round, @fun _ ι => wp_loop_le_of_inv (good _) I (fun s => ι (Φ s)) h₀
    (fun s _ i o => (round s i).sure _ o) fun s i => ?_⟩
  obtain ⟨c, le, r⟩ := h s i
  replace le : ι τ + ι c ≤ ι (Φ s) := by simpa [add_comm] using cast_le (ι := ι) le
  obtain top | finite := eq_or_ne (ι τ + ι c) ⊤
  · exact le_top.trans (top ▸ le)
  grw [wp_le_add (c := ι (Φ s) - (ι τ + ι c)) (g := 0) (good (ans := ans) _), r.reading, add_comm _ (ι c), ← add_assoc,
    add_tsub_cancel_of_le le]
  rintro (s' | a) o
  · exact (ENNReal.le_sub_of_add_le_left finite (by simpa [add_comm (ι c)] using cast_le (ι := ι) (r.sure _ o).2)).trans
      le_self_add
  · exact zero_le

/-- A loop over a list that a round may leave; the round for `x` costs at most `c x`. -/
theorem forEachUntil_sum {f : β → σ → Alg S (σ ⊕ α)} (I : List β → σ → Prop) (c : β → B) (h₀ : I [] s)
    (h : ∀ u x v s, l = u ++ x :: v → I u s → Spends ans ok L p τ (f x s) (c x) (Sum.elim (I (u ++ [x])) P)) :
    Spends ans ok L p τ (forEachUntil l s f) ((l.map (c · + τ)).sum + τ) (Sum.elim (I l) P) := by
  refine loop (s := (l, s)) (fun z => ∃ u, l = u ++ z.1 ∧ I u z.2) (fun z => (z.1.map (c · + τ)).sum + τ)
    ⟨[], rfl, h₀⟩ ?_
  rintro ⟨_ | ⟨x, v⟩, s⟩ ⟨u, e, hu⟩
  · exact ⟨0, by simp, pure (by simpa [e] using hu)⟩
  · exact ⟨c x, le_self_add.trans le_self_add, (h u x v s e hu).map fun
      | .inl _, ha => ⟨⟨_, by simp [e], ha⟩, (add_assoc ..).ge⟩
      | .inr _, ha => ha⟩

variable [IsOrderedRing B]

/-- A loop with an invariant `I` and a decreasing measure `m`. -/
theorem loop_measure (I : σ → Prop) (m : σ → ℕ) (h₀ : I s)
    (h : ∀ s, I s → Spends ans ok L p τ (b s) r (Sum.elim (fun s' => I s' ∧ m s' < m s) P))
    (hN : m s ≤ N := by count_rounds) : Spends ans ok L p τ (.loop b s) ((N + 1) * (r + τ)) P :=
  (loop I (fun s => (m s + 1) * (r + τ)) h₀ fun s i => ⟨r, le_mul_of_one_le_left zero_le le_add_self, (h s i).imp fun
    | .inl _ => .imp_right fun lt => by rw [add_comm (r + τ), ← add_one_mul]; gcongr; exact_mod_cast Nat.mono_cast lt
    | .inr _ => id⟩).le (by gcongr)

private theorem sum_const_le (hN : l.length ≤ N) : (l.map fun _ => r + τ).sum + τ ≤ N * (r + τ) + τ := by
  grw [List.map_const', List.sum_replicate, nsmul_eq_mul, hN]

theorem forEachUntil {f : β → σ → Alg S (σ ⊕ α)} (I : List β → σ → Prop) (h₀ : I [] s)
    (h : ∀ u x v s, l = u ++ x :: v → I u s → Spends ans ok L p τ (f x s) r (Sum.elim (I (u ++ [x])) P))
    (hN : l.length ≤ N := by count_rounds) :
    Spends ans ok L p τ (forEachUntil l s f) (N * (r + τ) + τ) (Sum.elim (I l) P) :=
  (forEachUntil_sum I (fun _ => r) h₀ h).le (sum_const_le hN)

/-- A loop over a list; `Φ v s` bounds the cost of the rounds for the members `v` that remain. -/
theorem forEach_of_potential {f : β → σ → Alg S σ} (I : List β → σ → Prop) (Φ : List β → σ → B) (h₀ : I [] s)
    (h : ∀ u x v s, l = u ++ x :: v → I u s → ∃ c, c + τ ≤ Φ (x :: v) s ∧
      Spends ans ok L p τ (f x s) c fun s' => I (u ++ [x]) s' ∧ c + τ + Φ v s' ≤ Φ (x :: v) s) :
    Spends ans ok L p τ (forEach l s f) (Φ l s + τ) (I l) := by
  refine loop (s := (l, s)) (fun z => ∃ u, l = u ++ z.1 ∧ I u z.2) (fun z => Φ z.1 z.2 + τ) ⟨[], rfl, h₀⟩ ?_
  rintro ⟨_ | ⟨x, v⟩, s⟩ ⟨u, e, hu⟩
  · exact ⟨0, by simp, pure (by simpa [e] using hu)⟩
  · obtain ⟨c, le, round⟩ := h u x v s e hu
    exact ⟨c, le.trans le_self_add, round.map fun s' ha =>
      ⟨⟨_, by simp [e], ha.1⟩, (add_assoc ..).ge.trans (add_le_add_left ha.2 _)⟩⟩

/-- The round for `x` costs at most `c x`. -/
theorem forEach_sum {f : β → σ → Alg S σ} (I : List β → σ → Prop) (c : β → B) (h₀ : I [] s)
    (h : ∀ u x v s, l = u ++ x :: v → I u s → Spends ans ok L p τ (f x s) (c x) (I (u ++ [x]))) :
    Spends ans ok L p τ (forEach l s f) ((l.map (c · + τ)).sum + τ) (I l) :=
  forEach_of_potential I (fun v _ => (v.map (c · + τ)).sum) h₀ fun u x v s e hu =>
    ⟨c x, le_self_add, (h u x v s e hu).imp fun _ => (⟨·, le_rfl⟩)⟩

theorem forEach {f : β → σ → Alg S σ} (I : List β → σ → Prop) (h₀ : I [] s)
    (h : ∀ u x v s, l = u ++ x :: v → I u s → Spends ans ok L p τ (f x s) r (I (u ++ [x])))
    (hN : l.length ≤ N := by count_rounds) : Spends ans ok L p τ (forEach l s f) (N * (r + τ) + τ) (I l) :=
  (forEach_sum I (fun _ => r) h₀ h).le (sum_const_le hN)

/-! ## The cost of every execution, in whole numbers -/

section
variable {p : S.Query → ℕ} {r : ℕ}

theorem total (h : Costs ans ok p 0 t r P) : t.total ans p ≤ r := by simpa [Alg.total] using h.cost

theorem calls_le (h : Costs ans ok 1 0 t r P) : t.callCount ans ≤ r := by
  simpa [← Pi.one_def] using h.cost

theorem events (h : Costs ans ok 1 1 t r P) : t.events (.on ans) ≤ r := by simpa [← Pi.one_def] using h.cost

end

end Spends

end Alg

end QL
