/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Oblivious.Run
public import QL.Run.Short.Sim.Plain
import QL.Poly.Machine.Interpreter
public import QL.Text.Alg.Cost.Events
public import QL.Text.Alg.Cost.Rounds

/-! # Runs of the tree machine with a host, stopped after a number of rounds

`rounds` is the run, read in any domain. `value E` reads it as `Alg.wp` reads a text; if the code carries out a text,
the value of the run is at most that of the text and a charge for the stop. -/

public section

namespace QL.Machine

open QL.BinaryTree Alg
open scoped ENNReal

/-! ## The run -/

section
universe u v
variable {X : Type u} {Y : Type v} (halt : BinaryTree → X) (stop : X) (host : BinaryTree → (BinaryTree → X) → X)

/-- At most `n` rounds from the value `v` and the stack `k`: `halt y` at the result `y`, `stop` if the rounds are
used up, `host v f` if the host is asked `v` and the run goes on as `f` says. -/
@[expose] def rounds : ℕ → BinaryTree → BinaryTree → X
  | _, v, nil => halt v
  | 0, _, _ ⫶ _ => stop
  | n + 1, v, c ⫶ k => if c.Own then rounds n (next v c k).1 (next v c k).2 else host v fun u => rounds n u k

variable {halt stop host} {n : ℕ} {v c k : BinaryTree}

@[simp] theorem rounds_nil : rounds halt stop host n v nil = halt v := by cases n <;> rfl

theorem rounds_step (h : c.Own) :
    rounds halt stop host (n + 1) v (c ⫶ k) = rounds halt stop host n (next v c k).1 (next v c k).2 := ite_eq_left h

theorem rounds_host (h : ¬c.Own) :
    rounds halt stop host (n + 1) v (c ⫶ k) = host v fun u => rounds halt stop host n u k := ite_eq_right h

/-- Two readings of the run that are related at its ends and at each call are related. -/
theorem rounds_rel {R : X → Y → Prop} {halt' : BinaryTree → Y} {stop' : Y} {host' : BinaryTree → (BinaryTree → Y) → Y}
    (h₁ : ∀ y, R (halt y) (halt' y)) (h₂ : R stop stop')
    (h₃ : ∀ v f g, (∀ u, R (f u) (g u)) → R (host v f) (host' v g)) (n v k) :
    R (rounds halt stop host n v k) (rounds halt' stop' host' n v k) := by
  fun_induction rounds halt stop host n v k with
  | case1 => simpa using h₁ _
  | case2 => exact h₂
  | case3 _ _ _ _ h ih => exact rounds_step (halt := halt') h ▸ ih
  | case4 _ _ _ _ h ih => exact rounds_host (halt := halt') h ▸ h₃ _ _ _ ih

/-- Steps without the host lead to the result. -/
theorem rounds_of_loose {y : BinaryTree} (h : Loose n v k y nil) : rounds halt stop host n v k = halt y := by
  generalize e : nil = l at h
  induction h with
  | refl => exact e ▸ rounds_nil
  | step hc _ _ ih => exact (rounds_step hc).trans (ih e)

theorem rounds_of_steps {y : BinaryTree} (h : Steps n v k y nil) : rounds halt stop host n v k = halt y :=
  rounds_of_loose h.loose

variable (halt stop host) (mark : BinaryTree → X → X) in
/-- The same run with its marks: `mark v x` if an instruction whose number is not written as a `tag` finds `v` and the
run goes on as `x`. -/
@[expose] def recorded : ℕ → BinaryTree → BinaryTree → X
  | _, v, nil => halt v
  | 0, _, _ ⫶ _ => stop
  | n + 1, v, c ⫶ k =>
    if c.Own then (if c.hd.hd = nil then fun x => x else mark v) (recorded n (next v c k).1 (next v c k).2)
    else host v fun u => recorded n u k

variable {mark : BinaryTree → X → X}

@[simp] theorem recorded_nil : recorded halt stop host mark n v nil = halt v := by cases n <;> rfl

theorem recorded_plain (h : c.Own) (h' : c.hd.hd = nil) :
    recorded halt stop host mark (n + 1) v (c ⫶ k) = recorded halt stop host mark n (next v c k).1 (next v c k).2 := by
  simp only [recorded, h, h', ite_true]

theorem recorded_mark (h : c.Own) (h' : c.hd.hd ≠ nil) : recorded halt stop host mark (n + 1) v (c ⫶ k) =
    mark v (recorded halt stop host mark n (next v c k).1 (next v c k).2) := by
  simp only [recorded, h, h', ite_true, ite_false]

theorem recorded_host (h : ¬c.Own) :
    recorded halt stop host mark (n + 1) v (c ⫶ k) = host v fun u => recorded halt stop host mark n u k :=
  ite_eq_right h

/-- The marks are not seen. -/
theorem recorded_id : recorded halt stop host (fun _ x => x) n v k = rounds halt stop host n v k := by
  fun_induction rounds halt stop host n v k with
  | case1 => exact recorded_nil
  | case2 => rfl
  | case3 _ _ c _ h ih =>
    by_cases h' : c.hd.hd = nil
    exacts [(recorded_plain h h').trans ih, (recorded_mark h h').trans ih]
  | case4 _ _ _ _ h ih => exact (recorded_host h).trans (congrArg _ (funext ih))

end

/-! ## The value of a run -/

variable {S : Interface} [InterfaceCode S] {V : Type} [CompleteLattice V] {n : ℕ}
  {v k : BinaryTree}

/-- The bound `E` for the calls, read on values: nothing is claimed of a value that is not a query. -/
@[expose] noncomputable def onValues (E : ∀ q, (S.Answer q → V) → V) (v : BinaryTree) (g : BinaryTree → V) : V :=
  ⨅ (q) (_ : v = InterfaceCode.q q), E q fun a => g (enc a)

/-- The bound for `f` at the result, `a` being paid if the rounds are used up. -/
noncomputable abbrev value (E : ∀ q, (S.Answer q → V) → V) (f : BinaryTree → V) (a : V) :
    ℕ → BinaryTree → BinaryTree → V :=
  rounds f a (onValues E)

section
variable {E : ∀ q, (S.Answer q → V) → V} {f g : BinaryTree → V} {a b : V}

theorem onValues_le (q : S.Query) : onValues E (InterfaceCode.q q) g ≤ E q fun a => g (enc a) :=
  iInf_le_of_le q (iInf_le _ rfl)

theorem onValues_cases (inj : (InterfaceCode.q (S := S)).Injective) (v : BinaryTree) :
    (∃ q, v = InterfaceCode.q q ∧ ∀ {V : Type} [CompleteLattice V] (E : ∀ q, (S.Answer q → V) → V) g,
      onValues E v g = E q fun a => g (enc a)) ∨
    ∀ {V : Type} [CompleteLattice V] (E : ∀ q, (S.Answer q → V) → V) g, onValues E v g = ⊤ := by
  by_cases h : ∃ q : S.Query, v = InterfaceCode.q q
  · obtain ⟨q, rfl⟩ := h
    exact .inl ⟨q, rfl, fun E g => by simp [onValues, inj.eq_iff]⟩
  · exact .inr fun E g => by simp [onValues, not_exists.1 h]

/-- If no run with answers in `ans` uses up the rounds, the price of the stop does not matter. -/
theorem value_le_of_halts (inj : (InterfaceCode.q (S := S)).Injective) {ans : AllowedAnswers S}
    (mono : ∀ q g g', (∀ a, ans q a → g a ≤ g' a) → E q g ≤ E q g') {c : ℝ≥0∞}
    (h : value ((Laws.on ans).fn 0) 0 c n v k < c) : value E f a n v k ≤ value E f b n v k := by
  fun_induction rounds f a (onValues E) n v k with
  | case1 => simp
  | case2 => exact (h.ne rfl).elim
  | case3 _ _ _ _ hc ih => simp only [value, rounds_step hc] at h ⊢; exact ih h
  | case4 _ v _ _ hc ih =>
    simp only [value, rounds_host hc] at h ⊢
    obtain ⟨q, -, e⟩ | e := onValues_cases inj v <;> rw [e] at h
    · rw [e, e]
      exact mono q _ _ fun y hy => ih _ ((le_add_self.trans (Laws.le_fn_on hy)).trans_lt h)
    · exact (not_top_lt h).elim

end

/-! ## The code of a text -/

/-- The program `c` with the host as its oracle. -/
@[expose] def hosted (c : BinaryTree) : BinaryTree := comp (.pair (quote circ) .id) c

theorem steps_hosted (c x : BinaryTree) : Steps 6 x (hosted c ⫶ nil) (circ ⫶ x) (c ⫶ nil) :=
  .tag (Eval.quote.pair .id _)

variable {α : Type} [Enc α] {ans : AllowedAnswers S} {c x : BinaryTree} {t : Alg S α} {K : ℕ} {τ a : ℝ≥0∞}
  {f : BinaryTree → ℝ≥0∞}

/-- Each round is charged `τ`, to pay for the stop. -/
theorem _root_.QL.Sim.value_price_le (h : Sim ans c x t K) {E : Fn S} (hE : E.Good ans) (stop : a ≤ n * τ) :
    value E f a n x (hosted c ⫶ nil) ≤
      6 * τ + (K * τ + t.wp ((E.price τ).price (K * τ)) (K * τ) fun y => f (enc y)) := by
  have saved (m : ℕ) : ((n - m : ℕ) : ℝ≥0∞) * τ ≤ τ + (n - (m + 1) : ℕ) * τ := by
    rw [← one_add_mul]
    gcongr
    exact_mod_cast (by omega)
  have charge {m : ℕ} {y z : ℝ≥0∞} (h : y ≤ (n - m : ℕ) * τ + z) : y - (n - (m + 1) : ℕ) * τ ≤ τ + z :=
    tsub_le_iff_left.2 (h.trans ((add_le_add_left (saved m) z).trans_eq (by ring)))
  have := h.le_of_steps (n := n) (τ := τ) (steps_hosted c x) (fun m v k => value E f a m v k - (n - m : ℕ) * τ)
    (hE.price τ) (f := fun y => f (enc y)) (fun _ _ _ => tsub_eq_zero_of_le stop) (fun m v c k hc => ?_)
    (fun m q k _ => ?_) fun m y _ => by simp
  · simpa using this
  · rw [value, rounds_step hc]; exact charge le_add_tsub
  · rw [value, rounds_host circ_op]
    exact charge ((onValues_le q).trans (hE.le q _ _ _ fun _ _ => le_add_tsub))

/-- Without a price for the stop, the value of the run is at most that of the text. -/
theorem _root_.QL.Sim.value_zero_le (h : Sim ans c x t K) {E : Fn S} (hE : E.Good ans) :
    value E f 0 n x (hosted c ⫶ nil) ≤ t.wp E 0 fun y => f (enc y) := by
  have := h.value_price_le (n := n) (τ := 0) (f := f) hE (mul_zero _).ge
  simp only [mul_zero, zero_add] at this
  exact this.trans (wp_mono_fn hE le_rfl fun _ _ _ => by simp [Fn.price])

/-- For oracles with laws in `L`, on queries that are `ok`: the charge is that of the expected number of rounds. -/
theorem _root_.QL.Sim.value_laws_le (h : Sim ans c x t K) {L : Laws S} (hL : ∀ p, (L.fn p).Good ans)
    {ok : S.Query → Prop} (asks : t.Asks ans ok) {p : S.Query → ℝ≥0∞} (stop : a ≤ n * τ) :
    value ((L.fn p).restrict ok) f a n x (hosted c ⫶ nil) ≤
      t.wp (L.fn p) 0 (fun y => f (enc y)) + (6 + K + (K + 1) * t.events L) * τ := by
  have priced : t.wp ((((L.fn p).restrict ok).price τ).price (K * τ)) (K * τ) (fun y => f (enc y)) ≤
      t.wp (L.fn (p + ((K + 1) * τ) • 1)) (0 + (K + 1) * τ * 1) ((fun y => f (enc y)) + ((K + 1) * τ) • 0) := by
    refine wp_le (c := 0) (hL _) (by simp [add_mul]) (fun q o g => ?_) (by simp) |>.trans_eq (zero_add _)
    refine (add_le_add_right (add_le_add_right (iInf_le _ (asks q o)) _) _).trans_eq ?_
    simp only [Laws.fn, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]; ring
  calc _ ≤ _ := h.value_price_le ((hL p).restrict ok) stop
    _ ≤ 6 * τ + (K * τ + (t.wp (L.fn p) 0 (fun y => f (enc y)) + (K + 1) * τ * t.events L)) := by
      gcongr
      exact priced.trans ((wp_add (hL _) le_rfl fun _ _ _ => Laws.fn_add).trans (add_le_add_right wp_smul_le _))
    _ = _ := by ring

/-- For a text that makes at most `E` calls and rounds in every execution, fewer than `n` rounds are made. -/
theorem _root_.QL.Sim.halts (h : Sim ans c x t K) {E : ℕ} (hE : t.events (.on ans) ≤ E) (hn : 6 + K + (K + 1) * E < n) :
    value ((Laws.on ans).fn 0) 0 n n x (hosted c ⫶ nil) < n := by
  have bound := h.value_laws_le (n := n) (f := 0) (a := n) (L := .on ans) (Laws.good_of fun _ _ h => h) (ok := ⊤)
    (fun _ _ => trivial)
    (p := 0) (mul_one _).ge
  have all : ((Laws.on ans).fn 0).restrict ⊤ = (Laws.on ans).fn 0 := by funext q g; simp [Fn.restrict]
  rw [all, show (fun y : α => (0 : BinaryTree → ℝ≥0∞) (enc y)) = 0 from rfl, wp_zero, zero_add, mul_one] at bound
  refine bound.trans_lt (lt_of_le_of_lt ?_ (Nat.cast_lt.2 hn))
  push_cast; gcongr

/-- The run is stopped after twice the rounds that `E` calls and rounds of the text need; `ε` is the probability of the
stop (Markov's inequality, if `E` bounds only their mean). -/
theorem _root_.QL.Sim.stopped (h : Sim ans c x t K) (inj : (InterfaceCode.q (S := S)).Injective) {L : Laws S}
    (hL : ∀ p, (L.fn p).Good ans) {ok : S.Query → Prop} (asks : t.Asks ans ok) {E : ℕ}
    (hn : 2 * (6 + K + (K + 1) * E) ≤ n) :
    ∃ ε : ℝ≥0∞, (t.events L ≤ E → ε ≤ 1 / 2) ∧ (t.events (.on ans) ≤ E → ε = 0) ∧ ∀ f a,
      value ((L.fn 0).restrict ok) f a n x (hosted c ⫶ nil) ≤ t.wp (L.fn 0) 0 (fun y => f (enc y)) + ε * a := by
  have free (f) : value ((L.fn 0).restrict ok) f 0 n x (hosted c ⫶ nil) ≤ t.wp (L.fn 0) 0 fun y => f (enc y) := by
    simpa using h.value_laws_le (τ := 0) hL asks (mul_zero _).ge
  by_cases always : t.events (.on ans) ≤ E
  · refine ⟨0, fun _ => zero_le, fun _ => rfl, fun f a => ?_⟩
    have mono (q g g') (le : ∀ a, ans q a → g a ≤ g' a) : (L.fn 0).restrict ok q g ≤ (L.fn 0).restrict ok q g' := by
      simpa using ((hL 0).restrict ok).le q g g' 0 (by simpa using le)
    simpa using (value_le_of_halts inj mono (h.halts always (by omega))).trans (free f)
  by_cases mean : t.events L ≤ E
  · refine ⟨1 / 2, fun _ => le_rfl, fun e => (always e).elim, fun f a => ?_⟩
    have pos : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    refine (h.value_laws_le (τ := a / n) hL asks (ENNReal.mul_div_cancel pos (by simp)).ge).trans
      (add_le_add_right ?_ _)
    have rounds : 6 + K + (K + 1) * t.events L ≤ 1 / 2 * n := by
      rw [one_div, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
      exact le_trans (by gcongr) (by exact_mod_cast hn : 2 * (6 + K + (K + 1) * E : ℝ≥0∞) ≤ n)
    calc _ ≤ 1 / 2 * n * (a / n) := mul_le_mul_left rounds _
      _ = 1 / 2 * a := by rw [mul_assoc, ENNReal.mul_div_cancel pos (by simp)]
  · refine ⟨⊤, fun e => (mean e).elim, fun e => (always e).elim, fun f a => ?_⟩
    by_cases ha : a = 0
    · simpa [ha] using free f
    · simp [ha]

end QL.Machine
