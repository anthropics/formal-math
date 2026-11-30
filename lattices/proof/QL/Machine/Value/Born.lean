/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Value.Mean
public import PaperDefs.Common.Programs
public import Crypto.World.Instrument
public import Crypto.Machine.Exec
import Crypto.World.Density

/-! # The mean over the measurements and over the answers of the oracles, as a valuation -/

public section

namespace QL.Tape

open Crypto Crypto.Comp Crypto.Quantum ITree Matrix
open scoped ENNReal

variable {Ω α β : Type} {ar : Arity Ω Empty}

/-- The exchanges so far and the state of the qubits, up to a factor. -/
abbrev Seen (ar : Arity Ω Empty) : Type := Transcript ar × Σ n, Ket n

/-- No exchanges yet, and `w` qubits in the state `|0…0⟩`. -/
noncomputable abbrev Seen.start (ar : Arity Ω Empty) (w : ℕ) : Seen ar := ([], ⟨w, Ket.zero w⟩)

/-- The probability of the part `φ` of the state `ψ`. -/
@[expose] noncomputable def share {m n : ℕ} (φ : Ket m) (ψ : Ket n) : ℝ≥0∞ := .ofReal (nsq φ / nsq ψ)

/-- The zero vector, which only outcomes of probability zero leave, is read as `|0…0⟩`. -/
@[expose] noncomputable def live {n : ℕ} (ψ : Ket n) : Ket n := if nsq ψ = 0 then Ket.zero n else ψ

/-- Calls are answered with the laws `K` and logged; measurements follow Born's rule. -/
@[expose] noncomputable def drawn (K : OracleLaw ar) : FnT (effSig ar.qsig) (Seen ar)
  | ⟨.call o, q⟩, f, (x, ψ) => ∑ a, K x o q a * f a (⟨o, q, a⟩ :: x, ψ)
  | ⟨.gate g, q⟩, f, (x, ⟨n, ψ⟩) => f () (x, ⟨n, onWires g.mat q n *ᵥ live ψ⟩)
  | ⟨.measure, q⟩, f, (x, ⟨n, ψ⟩) => ∑ b, share (measP q b *ᵥ live ψ) (live ψ) * f b (x, ⟨n, measP q b *ᵥ live ψ⟩)
  | ⟨.alloc, m⟩, f, (x, ⟨n, ψ⟩) => f () (x, ⟨n + m, extendK n m *ᵥ live ψ⟩)
  | ⟨.free, m⟩, f, (x, ⟨n, ψ⟩) =>
      ∑ z, share (traceK (n - m) n z *ᵥ live ψ) (live ψ) * f () (x, ⟨n - m, traceK (n - m) n z *ᵥ live ψ⟩)
  | _, _, _ => 0

/-- The mean of `f` at the result and the exchanges, from the exchanges `x` and the state `ψ`. -/
@[expose] noncomputable def worth (K : OracleLaw ar) (t : Comp ar.qsig α) (f : α → Transcript ar → ℝ≥0∞)
    (x : Transcript ar) {n : ℕ} (ψ : Ket n) : ℝ≥0∞ := val (drawn K) t (fun a μ => f a μ.1) (x, ⟨n, ψ⟩)

variable {K : OracleLaw ar} {t : Comp ar.qsig α} {x y : Transcript ar} {m n w : ℕ} {ψ : Ket n} {μ : Seen ar}

/-! ## One effect -/

theorem live_of_ne (h : nsq ψ ≠ 0) : live ψ = ψ := ite_eq_right h

theorem nsq_live (ψ : Ket n) : nsq (live ψ) ≠ 0 := by
  unfold live; split
  · simp [nsq_pi_single]
  · assumption

theorem eq_zero_of_nsq (h : nsq ψ = 0) : ψ = 0 := funext fun z => by
  simpa using (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h z (Finset.mem_univ _)

private theorem sum_share {ι : Type} [Fintype ι] {φ : ι → Ket m} (h : ∑ i, nsq (φ i) = nsq (live ψ)) :
    ∑ i, share (φ i) (live ψ) = 1 := by
  simp only [share]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => div_nonneg (nsq_nonneg _) (nsq_nonneg _), ← Finset.sum_div, h,
    div_self (nsq_live ψ), ENNReal.ofReal_one]

theorem share_mul (φ : Ket m) (h : nsq ψ ≠ 0) : share φ ψ * .ofReal (nsq ψ) = .ofReal (nsq φ) := by
  rw [share, ← ENNReal.ofReal_mul (div_nonneg (nsq_nonneg _) (nsq_nonneg _)), div_mul_cancel₀ _ h]

private theorem sum_law (p : PMF (BitVec m)) : ∑ a, p a = 1 := (tsum_fintype _).symm.trans p.tsum_coe

/-- An effect is a call, or it has finitely many outcomes that depend on the qubits alone. -/
theorem call_or_outcomes (e : Eff Ω Empty) (q : ar.qsig.effects.In e) (ψ : Σ n, Ket n) : (∃ o, e = .call o) ∨
    (∀ a es, Trace.exchanges (⟨e, q, a⟩ :: es) = Trace.exchanges es) ∧ ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ≥0∞) (a :
      ι → ar.qsig.effects.Out e)
      (φ : ι → Σ n, Ket n), (∑ i, c i = 1 ∨ e = .abort ∧ IsEmpty ι) ∧ (∀ i, (φ i).1 = topAfter ψ.1 e q) ∧
        ∀ K x f, drawn K ⟨e, q⟩ f (x, ψ) = ∑ i, c i * f (a i) (x, φ i) := by
  obtain ⟨n, ψ⟩ := ψ
  cases e with
  | call o => exact .inl ⟨o, rfl⟩
  | qcall o | idle o => exact o.elim
  | gate g =>
    exact .inr ⟨fun _ _ => rfl, Unit, inferInstance, 1, id, fun _ => ⟨n, onWires g.mat q n *ᵥ live ψ⟩, by simp,
      fun _ => rfl,
      by simp [drawn]⟩
  | alloc =>
    exact .inr ⟨fun _ _ => rfl, Unit, inferInstance, 1, id, fun _ => ⟨n + q, extendK n q *ᵥ live ψ⟩, by simp, fun _ =>
      rfl,
      by simp [drawn]⟩
  | measure =>
    exact .inr ⟨fun _ _ => rfl, Bool, _, _, id, fun b => ⟨n, measP q b *ᵥ live ψ⟩, .inl (sum_share (nsq_measP_sum q _)),
      fun _ => rfl, fun _ _ _ => rfl⟩
  | free =>
    exact .inr ⟨fun _ _ => rfl, _, _, _, fun _ => (), fun z => ⟨n - q, traceK (n - q) n z *ᵥ live ψ⟩,
      .inl (sum_share (nsq_traceK_sum (Nat.sub_le n q) _)), fun _ => rfl, fun _ _ _ => rfl⟩
  | abort =>
    exact .inr ⟨fun _ _ => rfl, Empty, inferInstance, nofun, nofun, nofun, .inr ⟨rfl, inferInstance⟩, nofun,
      by simp [drawn]⟩

/-- Every effect but abort has finitely many outcomes, of total probability one. -/
private theorem exists_outcomes (K : OracleLaw ar) (e : Eff Ω Empty) (q : ar.qsig.effects.In e) (μ : Seen ar) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ≥0∞) (a : ι → ar.qsig.effects.Out e) (ν : ι → Seen ar),
      (∑ i, c i = 1 ∨ e = .abort ∧ IsEmpty ι) ∧ (∀ i, (ν i).2.1 = topAfter μ.2.1 e q) ∧
        ∀ f, drawn K ⟨e, q⟩ f μ = ∑ i, c i * f (a i) (ν i) := by
  obtain ⟨o, rfl⟩ | ⟨-, ι, _, c, a, φ, one, dim, eq⟩ := call_or_outcomes e q μ.2
  · exact ⟨_, _, _, id, fun a => (⟨o, q, a⟩ :: μ.1, μ.2), .inl (sum_law (K μ.1 o q)), fun _ => rfl, fun _ => rfl⟩
  · exact ⟨ι, _, c, a, fun i => (μ.1, φ i), one, dim, eq K μ.1⟩

theorem averages_drawn : Averages (drawn K) (·.2.1) := fun e q μ =>
  have ⟨ι, _, p, a, ν, one, rest⟩ := exists_outcomes K e q μ
  ⟨ι, _, p, a, ν, one.elim Eq.le fun ⟨_, _⟩ => by simp, rest⟩

theorem good_drawn : (drawn K).Good ⊤ := averages_drawn.good

theorem val_drawn_one (h : t.Total) : val (drawn K) t (fun _ _ => 1) μ = 1 := by
  induction t generalizing μ with
  | done => rfl
  | ask e q k ih =>
    obtain ⟨ι, _, p, a, ν, one | ⟨rfl, -⟩, -, eq⟩ := exists_outcomes K e q μ
    · simp only [val, eq, fun a μ => ih a (μ := μ) (h.next a), mul_one, one]
    · exact (not_all_abort _ h).elim

/-- At the end of a path its exchanges stand before the old ones. -/
theorem val_drawn_mono_along {f g : α → Seen ar → ℝ≥0∞} (h : ∀ es a, t.Path es a → ∀ φ,
    f a ((Trace.exchanges es).reverse ++ μ.1, φ) ≤ g a ((Trace.exchanges es).reverse ++ μ.1, φ)) :
    val (drawn K) t f μ ≤ val (drawn K) t g μ := by
  induction t generalizing μ with
  | done => exact h _ _ (.done _) μ.2
  | ask e q k ih =>
    obtain ⟨x, ψ⟩ := μ
    obtain ⟨o, rfl⟩ | ⟨quiet, ι, _, c, a, φ, -, -, eq⟩ := call_or_outcomes e q ψ
    · simp only [val, drawn]
      refine Finset.sum_le_sum fun a _ => mul_le_mul_right (ih a fun es b p φ => ?_) _
      simpa [Trace.exchanges] using h _ b (.ask a p) φ
    · simp only [val, eq]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_right (ih _ fun es b p φ => quiet .. ▸ h _ b (.ask _ p) φ) _

/-- If `u` has all the paths of `t` that are worth something, with results that are worth more, it is worth more. -/
theorem val_le_of_paths {u : Comp ar.qsig β} {f g}
    (h : ∀ es a, t.Path es a → ∀ ν, f a ν ≠ 0 → ∃ b, u.Path es b ∧ ∀ ν, f a ν ≤ g b ν) :
    val (drawn K) t f μ ≤ val (drawn K) u g μ := by
  induction t generalizing u μ with
  | done a =>
    rcases eq_or_ne (f a μ) 0 with zero | pos
    · exact zero.trans_le zero_le
    obtain ⟨b, path, le⟩ := h _ _ (.done a) μ pos
    cases path
    exact le μ
  | ask e q k ih =>
    by_cases zero : ∀ es a, (ITree.ask e q k).Path es a → ∀ ν, f a ν ≤ 0
    · exact (averages_drawn.val_le_const zero).trans zero_le
    push Not at zero
    obtain ⟨_, a, path, ν, pos⟩ := zero
    obtain ⟨_, path', -⟩ := h _ _ path ν pos.ne'
    cases path
    cases path'
    refine good_drawn.mono_apply _ (fun r _ μ => ih r fun es a path ν pos => ?_) μ
    obtain ⟨b, path', le⟩ := h _ _ (.ask r path) ν pos
    cases path'
    exact ⟨b, ‹_›, le⟩

/-! ## The price of the exchanges -/

/-- The steps that the calls in `x` cost. -/
@[expose] def price (x : Transcript ar) : ℕ := (x.map fun e => ar.prices (.inl e.1)).sum

@[simp] theorem price_nil : price ([] : Transcript ar) = 0 := rfl

@[simp] theorem price_cons (o q a) : price (⟨o, q, a⟩ :: x) = ar.price o + price x := rfl

theorem price_append (x y : Transcript ar) : price (x ++ y) = price x + price y := by simp [price]

/-- The exchanges along a path cost what its calls cost. -/
theorem price_exchanges (es : Trace ar.qsig) :
    price (Trace.exchanges es).reverse = Trace.weight (Eff.charge ar.prices) es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [Trace.weight_cons, ← ih]
    obtain ⟨_ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | _ | _ | _ | _ | _, _, _⟩ := e <;>
      simp [Trace.exchanges, Eff.charge, Arity.prices, price, add_comm]

/-- At the end of a path the exchanges cost what its calls cost. -/
theorem val_drawn_mono_of_price {f g : α → Seen ar → ℝ≥0∞} (h : ∀ es a, t.Path es a → ∀ ν : Seen ar,
    price ν.1 = price μ.1 + Trace.weight (Eff.charge ar.prices) es → f a ν ≤ g a ν) :
    val (drawn K) t f μ ≤ val (drawn K) t g μ :=
  val_drawn_mono_along fun es a p _ => h es a p _ (by rw [price_append, price_exchanges, add_comm])

end QL.Tape
