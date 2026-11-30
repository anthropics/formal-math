/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Host.Stacks.Basic
import QL.Run.Long.Stack.Contents
public import QL.Run.Short.Sim.Plain

/-! # A short mark is written on the stack `0` and recorded from there -/

public section

namespace QL.Tape

open QL.BinaryTree hiding id

private theorem eval_turn (l r : List Bool) :
    Eval (loop turnC) (enc l ⫶ enc r) (enc (l.reverse ++ r)) (27 * (l.length + 1)) := by
  induction l generalizing r with
  | nil =>
    exact fun k => (StepsIf.tag (((Eval.fst.pair .id).comp (.cond_nil (Eval.quote.pair .snd)) _).trans
      (Eval.cond_cons .id k))).mono (by simp)
  | cons b l ih =>
    have round : Eval turnC (enc (b :: l) ⫶ enc r) (nil ⫶ enc l ⫶ enc (b :: r)) 24 :=
      (Eval.fst.pair (x := (enc b ⫶ enc l) ⫶ enc r) .id).comp
        (.cond_cons (Eval.quote.pair ((Eval.fst.comp .snd).pair ((Eval.fst.comp .fst).pair .snd))))
    rw [List.reverse_cons, List.append_assoc]
    exact fun k => (StepsIf.tag ((round _).trans (Eval.cond_nil (ih (b :: r)) k))).mono (by simp; omega)

namespace World

open scoped ENNReal

variable {ω : Type} {W : World ω} {v c k : BinaryTree} {σ : St} {μ : ω} {m n t : ℕ}

private theorem Room.back (r : W.Room v (c ⫶ k) (m + 1)) : W.Room nil k m :=
  r.new ((New.mem (nil_mem_subs _)).cons (.mem (mem_right (mem_right (by simp))))) (by omega)

/-- Steps, then a symbol is pushed on the stack `0`. -/
private theorem steps_push (wide : 0 < W.width) {s : Sym} (p : Steps t v c (enc ((0 : ℕ), s)) (pushC ⫶ k))
    (r : W.Room v c (14 * t + (m + 1))) (low : ((σ 0).length : ℕ∞) < W.height) :
    W.T n v c σ μ ≤ (t + 1 : ℕ) * W.τ + W.T n nil k (σ.put 0 [s]) μ ∧ W.Room nil k m := by
  refine ⟨?_, (r.steps p le_rfl).back⟩
  cases n with
  | zero => simp [W.zero]
  | succ n =>
    grw [W.steps p r (by omega), W.push n 0 s k σ μ wide low (r.steps p (n := 0) (by omega)).fits, W.mono n]
    exact le_of_eq (by push_cast; rw [← add_assoc, ← add_one_mul])

private theorem lay (wide : 0 < W.width) (l : List Bool) (r : W.Room (enc l) (loop layC ⫶ k) (400 * (l.length + 1) + m))
    (low : ((σ 0).length + l.length : ℕ) ≤ W.height) :
    W.T n (enc l) (loop layC ⫶ k) σ μ ≤ (25 * (l.length + 1) : ℕ) * W.τ + W.T n nil k (σ.put 0 (laid l)) μ ∧
      W.Room nil k m := by
  induction l generalizing σ with
  | nil =>
    have p : Steps 11 nil (loop layC ⫶ k) nil k :=
      .tag (((Eval.id.pair .id).comp (.cond_nil .quote) _).trans (Eval.cond_cons .id k))
    refine ⟨(W.steps p r (by omega) ..).trans ?_, r.steps p (by omega)⟩
    rw [laid_nil, St.put_nil]
    gcongr; simp
  | cons b l ih =>
    let rest := (ofUnary 5 ⫶ snd ⫶ enc (b :: l)) ⫶ .cond (loop layC) .id ⫶ k
    have p : Steps 19 (enc (b :: l)) (loop layC ⫶ k) (enc ((0 : ℕ), some b)) (pushC ⫶ rest) :=
      .tag (.tag (((Eval.id.pair .id) _).trans (.tag (.tag ((Eval.quote.pair (Eval.quote.pair .fst)).andThen _ _)))))
    have q : Steps 4 nil rest (enc l) (loop layC ⫶ k) := .tag (.tag (.tag (.tag .refl)))
    rw [List.length_cons] at *
    obtain ⟨first, r₁⟩ := steps_push (n := n) (μ := μ) (σ := σ) (m := 400 * (l.length + 1) + m + 60) wide p
      (r.mono (by omega)) ((Nat.cast_lt.2 (by omega)).trans_le low)
    obtain ⟨others, r₂⟩ := ih (σ := σ.put 0 [some b]) (r₁.steps q (by omega))
      ((Nat.cast_le.2 (by simp; omega)).trans low)
    refine ⟨?_, r₂⟩
    grw [first, W.steps q r₁ (by omega), others]
    simp only [St.put_put, ← laid_cons, ← add_assoc, ← add_mul, ← Nat.cast_add]
    gcongr; omega

/-- The code `spillC` lays the bits `l` on the stack in linear time. -/
private theorem spill (wide : 0 < W.width) (l : List Bool) (r : W.Room (enc l) (spillC ⫶ k) (900 * l.length + 2000))
    (low : ((σ 0).length + (l.length + 1) : ℕ) ≤ W.height) :
    W.T n (enc l) (spillC ⫶ k) σ μ ≤ (52 * l.length + 70 : ℕ) * W.τ +
      W.T n nil (stampC ⫶ k) (σ.put 0 (l.map some ++ [none])) μ ∧ W.Room nil (stampC ⫶ k) 0 := by
  let k₁ := (ofUnary 5 ⫶ .id ⫶ enc l.reverse) ⫶ comp snd (comp (loop layC) stampC) ⫶ k
  have p₁ : Steps (27 * l.length + 38) (enc l) (spillC ⫶ k) (enc ((0 : ℕ), (none : Sym))) (pushC ⫶ k₁) :=
    .mono (((Eval.id.pair .quote).andThen _ _).trans (((List.append_nil l.reverse ▸ eval_turn l []).andThen _ _).trans
      (.tag (.tag (Eval.quote.andThen _ _))))) (by omega)
  have p₂ : Steps 6 nil k₁ (enc l.reverse) (loop layC ⫶ stampC ⫶ k) := .tag (.tag (.tag (.tag (.tag (.tag .refl)))))
  obtain ⟨h₁, r₁⟩ := steps_push (n := n) (μ := μ) (σ := σ) (m := 400 * l.length + 800) wide p₁ (r.mono (by omega))
    ((Nat.cast_lt.2 (by omega)).trans_le low)
  obtain ⟨h₂, r₂⟩ := lay (n := n) (μ := μ) (σ := σ.put 0 [none]) (m := 0) wide l.reverse
    (r₁.steps p₂ (by simp; omega)) ((Nat.cast_le.2 (by simp; omega)).trans low)
  refine ⟨?_, r₂⟩
  grw [h₁, W.steps p₂ r₁ (by omega), h₂]
  simp only [← add_assoc, ← add_mul, ← Nat.cast_add, List.length_reverse, St.put_put, laid,
    List.reverse_reverse]
  exact add_le_add_left (mul_le_mul_left (Nat.cast_le.2 (by omega)) _) _

variable (W) in
/-- The valuation `W` opens the mark of a record and stamps it as `m` says. -/
structure Stamps (m : Marking (ω → ℝ≥0∞)) : Prop where
  wide : 0 < W.width
  free : ⊤ ≤ W.most
  opens : ∀ n v k σ μ, dag (v ⫶ noteC ⫶ k) ≤ W.cap →
    W.T (n + 1) v (noteC ⫶ k) σ μ ≤ W.τ + W.T n v (spillC ⫶ k) σ μ
  stamp : ∀ n (v : BinaryTree) k (σ : St) μ, dag (nil ⫶ stampC ⫶ k) ≤ W.cap →
    W.T (n + 1) nil (stampC ⫶ k) (σ.put 0 (v.prefixCode.map some ++ [none])) μ ≤
      (1 + v.prefixCode.length : ℕ) * W.τ + m.mark v (W.T n nil k σ) μ

variable {mk : Marking (ω → ℝ≥0∞)} {cap : ℕ} {Y : ℕ∞}

/-- A short mark is opened, laid on the stack `0` and stamped. -/
theorem Stamps.note (h : W.Stamps mk) (room : (16 * cap : ℕ) ≤ W.cap) (high : Y + cap ≤ W.height)
    (d : dag (enc v.prefixCode ⫶ noteC ⫶ k) + noteCost v ≤ cap) (low : (σ 0).length ≤ Y) :
    W.T (n + 1) (enc v.prefixCode) (noteC ⫶ k) σ μ ≤ noteCost v * W.τ + mk.mark v (W.T n nil k σ) μ := by
  have inside : spillC ∈ noteC.subs := hd_mem (hd_mem (self_mem_subs noteC))
  have opened : New (enc v.prefixCode ⫶ noteC ⫶ k) (enc v.prefixCode ⫶ spillC ⫶ k) 2 :=
    (New.mem (mem_left (by simp))).cons
    ((New.mem (mem_right (mem_left inside))).cons (.mem (mem_right (mem_right (by simp)))))
  have few := opened.dag_le
  unfold noteCost at d ⊢
  obtain ⟨laid, stamped⟩ := spill (n := n) (μ := μ) (σ := σ) (k := k) h.wide v.prefixCode
    ⟨le_trans (Nat.cast_le.2 (by omega)) room, le_top.trans h.free, nofun⟩
    ((Nat.cast_add ..).trans_le ((add_le_add low (Nat.cast_le.2 (by omega))).trans high))
  grw [h.opens n _ k σ μ (le_trans (Nat.cast_le.2 (by omega)) room), laid, W.mono, h.stamp n v k σ μ stamped.fits,
    ← add_assoc, ← add_assoc, ← one_add_mul, ← add_mul]
  generalize v.prefixCode.length = len
  exact add_le_add_left (mul_le_mul_left (by exact_mod_cast (by omega : 1 + (52 * len + 70) + (1 + len) ≤ _)) _) _

/-- The same valuation with records, for which there is more room than the program knows of. -/
@[expose] noncomputable def Stamps.world (h : W.Stamps mk) (room : (16 * cap : ℕ) ≤ W.cap)
    (high : Y + cap ≤ W.height) : World ω :=
  have more {x : ℕ∞} (le : x ≤ cap) : x ≤ W.cap := le.trans (le_trans (Nat.cast_le.2 (by omega)) room)
  have marked v {k σ n μ} (low : (σ 0).length ≤ Y) :
      mk.mark v (W.T n nil k σ) μ ≤ mk.mark v (fun μ => ⨆ _ : (σ 0).length ≤ Y, W.T n nil k σ μ) μ := by simp [low]
  have guarded {v k σ n μ} (low : (σ 0).length ≤ Y) :
      W.τ + W.T n v k σ μ ≤ W.τ + ⨆ _ : (σ 0).length ≤ Y, W.T n v k σ μ := by rw [iSup_pos low]
  { T n v k σ μ := ⨆ _ : (σ 0).length ≤ Y, W.T n v k σ μ
    τ := W.τ, cap, marking := mk, width := W.width, height := Y
    zero _ _ _ _ := by simp [W.zero]
    mono _ _ _ _ _ := iSup_mono fun _ => W.mono ..
    step n v c k σ μ hc e d := iSup_le fun low => (W.step n v c k σ μ hc e (more d)).trans (guarded low)
    note n v k σ μ d _ := iSup_le fun low =>
      (h.note room high (by exact_mod_cast d) low).trans (add_le_add_right (marked v low) _)
    push n j s k σ μ hj hl d := iSup_le fun low => by
      refine (W.push n j s k σ μ hj (hl.trans_le (le_self_add.trans high)) (more d)).trans (guarded ?_)
      rw [St.put_apply]
      split
      · subst j
        exact (Nat.cast_succ _).trans_le (Order.add_one_le_of_lt hl)
      · exact low
    pop n j k σ μ hj d := iSup_le fun low => by
      refine (W.pop n j k σ μ hj (more d)).trans (guarded (le_trans ?_ low))
      rw [St.pop_apply]
      split <;> simp
    stamp n v k σ μ _ d := iSup_le fun low => (h.stamp n v k σ μ (more d)).trans
      (add_le_add_right (marked v ((Nat.cast_le.2 (by simp; omega)).trans low)) _) }

end World

end QL.Tape
