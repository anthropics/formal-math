/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.OnTape
public import QL.Text.Alg.Law.Basic
public import QL.Text.Alg.Cost.Total
public import QL.Run.Short.Basic
import QL.Run.Inside.Det
import QL.Run.Texts.Hosted
public import QL.Prob.Uniform.Coins
import QL.Text.Alg.Value.Always

/-! # Texts with coins on a uniform tape -/

public section

namespace QL

open Alg Cryptography
open scoped ENNReal

variable {α : Type} {t : Alg coinSig α}

/-- The mean of `g` at the end of the run of `t` on a uniform tape of length `k`. -/
private noncomputable def mean (t : Alg coinSig α) (k : ℕ) (g : Option (α × List Bool) → ℝ≥0∞) : ℝ≥0∞ :=
  𝔼⁻ ω ← Cryptography.coins k, (t.hosted tape ω).wp ((Laws.on ⊤).fn 0) 0 g

/-- One request: the bits that are read are uniform, and so is the rest of the tape. -/
private theorem ask_le {n k : ℕ} {c f : (Fin n → Bool) → ℝ≥0∞} {g}
    (enough : (Laws.on ⊤).fn (S := coinSig) (fun q => (q : ℕ)) n c ≤ k)
    (h : ∀ a (k' : ℕ), c a ≤ k' → f a ≤ 𝔼⁻ ω ← Cryptography.coins k', g (some (a, ω))) :
    Laws.fair.fn 0 n f ≤ mean (ask n) k g := by
  have left (a) : (n : ℝ≥0∞) + c a ≤ k := (Laws.le_fn_on (S := coinSig) trivial).trans enough
  obtain ⟨k, rfl⟩ : ∃ k', k = n + k' :=
    Nat.exists_eq_add_of_le (Nat.cast_le.1 (le_self_add.trans (left fun _ => false)))
  have rest (a) : c a ≤ k := (ENNReal.add_le_add_iff_left (ENNReal.natCast_ne_top n)).1 (by simpa using left a)
  refine (Laws.fn_le (x := _) (by rintro _ rfl; exact le_rfl)).trans ?_
  rw [Pi.zero_apply, zero_add, mean, coins_add, coins_eq_uniform n, PMF.tsum_bind_mul, PMF.tsum_map_mul]
  refine PMF.tsum_mul_mono fun a _ => (h a k (rest a)).trans_eq ?_
  rw [PMF.tsum_map_mul]
  refine PMF.tsum_mul_congr fun ω _ => .symm ((wp_tick _).trans ((zero_add _).trans (congrArg g ?_)))
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left]

/-- If `k` bits suffice for `t` and what follows, a uniform tape of length `k` is as good as fresh coins. -/
private theorem wp_le_mean {k : ℕ} {c f : α → ℝ≥0∞} {g} (enough : t.wp ((Laws.on ⊤).fn fun q => (q : ℕ)) 0 c ≤ k)
    (h : ∀ a (k' : ℕ), c a ≤ k' → f a ≤ 𝔼⁻ ω ← Cryptography.coins k', g (some (a, ω))) :
    t.wp (Laws.fair.fn 0) 0 f ≤ mean t k g := by
  induction t generalizing k with
  | pure a => exact h a k enough
  | note => exact h () k enough
  | ask n => exact ask_le enough h
  | bind t u ih ih' => exact ih enough fun a k' enough' => ih' a enough' h
  | loop b s ih =>
    let need s := (loop b s).wp ((Laws.on ⊤).fn fun q => (q : ℕ)) 0 c
    refine (wp_loop_le (fun s => ⨅ (k : ℕ) (_ : need s ≤ k), mean (loop b s) k g) (fun s => ?_) s).trans
      (iInf₂_le k enough)
    refine le_iInf₂ fun k enough => (zero_add _).trans_le ?_
    rw [show need s = _ from wp_loop_eq (Laws.good_top ..) b c s, zero_add] at enough
    refine (ih s enough (g := fun o => o.elim (g none) fun r => r.1.elim
      (fun y => ((loop b y).hosted tape r.2).wp ((Laws.on ⊤).fn 0) 0 g) fun a => g (some (a, r.2))) ?_).trans_eq ?_
    · rintro (y | a) k' enough'
      exacts [iInf₂_le k' enough', h a k' enough']
    · refine PMF.tsum_mul_congr fun ω _ => .symm ((wp_loop_eq (Laws.good_top ..) ..).trans ((zero_add _).trans ?_))
      refine (wp_bind ..).trans (congrArg _ (funext ?_))
      rintro (_ | ⟨_ | _, _⟩) <;> rfl

/-- On a uniform tape that is long enough the output has the law of the text. -/
theorem Alg.Law.onTape {μ} (h : t.Dist .fair μ) {k : ℕ} (enough : t.total ⊤ id ≤ k) :
    (Cryptography.coins k).map t.onTape = μ.map some := by
  classical
  refine PMF.eq_of_le fun o => ?_
  have indicator {β : Type} (ν : PMF β) (φ : β → Option α) : ν.map φ o = 𝔼⁻ b ← ν, if o = φ b then 1 else 0 := by
    rw [PMF.map_apply]
    exact tsum_congr fun b => by split_ifs <;> simp
  rw [indicator, indicator, ← h]
  refine (wp_le_mean (g := fun r => if o = r.map Prod.fst then 1 else 0) enough fun a k' _ => ?_).trans
    (PMF.tsum_mul_mono fun ω _ => wp_le_const fun r out => ?_)
  · by_cases e : o = some a <;> simp [e, PMF.tsum_coe]
  · rw [Alg.onTape, out.val_eq]

/-- The run on such a tape ends. -/
theorem Alg.Law.exists_out_tape {μ} (h : t.Dist .fair μ) {ω : List Bool} (enough : t.total ⊤ id ≤ ω.length) :
    ∃ r, (t.hosted tape ω).Out ⊤ (some r) := by
  classical
  have all : 1 ≤ 𝔼⁻ ω' ← Cryptography.coins ω.length, if ∃ r, (t.hosted tape ω').Out ⊤ (some r) then 1 else 0 := by
    refine le_trans (by simp [h _, PMF.tsum_coe]) ((wp_le_mean (f := fun _ => 1) (g := (·.elim 0 fun _ => 1)) enough
      fun _ _ _ => by simp).trans (PMF.tsum_mul_mono fun ω _ => wp_le_const ?_))
    rintro (_ | r) out
    exacts [zero_le, (ite_eq_left ⟨r, out.mono fun q : Empty => q.elim⟩).ge]
  rw [PMF.tsum_mul_ite, ENNReal.one_le_ofReal] at all
  exact PMF.mem_of_one_le_pr (a := ω) all (mem_support_coins.2 rfl)

theorem Alg.Law.isSome_onTape {μ} (h : t.Dist .fair μ) {ω : List Bool} (enough : t.total ⊤ id ≤ ω.length) :
    (t.onTape ω).isSome := by
  obtain ⟨r, out⟩ := h.exists_out_tape enough
  rw [Alg.onTape, out.val_eq]
  rfl

/-- Polynomially many coins suffice. -/
theorem Brisk.exists_coins {Γ : Ctx} {β : Γ.ι → Type} [∀ i, Enc (β i)] {t : ∀ i, Alg coinSig (β i)}
    (h : Brisk Γ (fun _ => ⊤) t) : Γ.Bdd fun i k => (t i).total ⊤ id ≤ k := by
  obtain ⟨E, hE, events⟩ := h.events
  obtain ⟨M, hM, asks⟩ := h.feas.asks
  refine ⟨_, hM.mul hE, fun i => total_le_of_events (fun n asked => ?_) (events i)⟩
  exact le_trans (by simp [InterfaceCode.q]) (asks i n asked)

/-- The run on a tape is a computation in polynomial time. -/
theorem Brisk.hosted_tape {Γ : Ctx} {β : Γ.ι → Type} [∀ i, Enc (β i)] {t : ∀ i, Alg coinSig (β i)}
    {ω : Γ.ι → List Bool} (h : Brisk Γ (fun _ => ⊤) t) (hω : Poly Γ ω) :
    Brisk Γ (fun _ => ⊤) fun i => (t i).hosted tape (ω i) := by
  refine h.hosted (h := fun _ => tape) (I := fun _ _ => True) (fun _ _ _ _ _ _ _ _ _ => ⟨trivial, trivial⟩)
    (fun _ => trivial) hω (.const 0) ?_ (.bind .tick (.pure ?_)) (fun _ _ _ => trivial) (.const 1)
    fun _ _ _ _ _ => wp_tick_le.trans (by simp)
  · rintro i n s - - _ ⟨_, -, rfl⟩ r e
    obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    exact leafCount_le_of_sublist (List.drop_sublist ..)
  · have count : PolyU _ fun p : (Γ.query (fun _ => coinSig) fun i q => (t i).Asked ⊤ q).ι => p.2.1 :=
      @Poly.var _ _ (fun _ => ⟨InterfaceCode.q (S := coinSig)⟩) _
    poly [count]

end QL
