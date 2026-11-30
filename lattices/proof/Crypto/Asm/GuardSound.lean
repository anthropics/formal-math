/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.ArithSound
public import Crypto.Asm.Guard
public import Crypto.Asm.Runs
import Crypto.Asm.Lift
import Batteries.Data.Nat.Bitwise.Lemmas

/-! # The code of conditions is correct -/

namespace Crypto.Asm

open Prog (Store)

variable {M : WriteSet} {T N td ta v v' : ℕ} {C : Store} {e x y : Arith}

/-- From `C`, using temporaries from `td`, `ta` on, the guard tells whether `P`. -/
@[expose] public def Guard.Decides (g : Guard) (td ta T N : ℕ) (C : Store) (P : Prop) : Prop :=
  ∃ D, g.pre.Exec (.temps td ta) T C D N ∧ (g.test.Holds D ↔ (P ↔ g.pos))

namespace Guard

variable {g : Guard} {P : Prop}

public theorem Decides.not (h : g.Decides td ta T N C P) : g.not.Decides td ta T N C ¬P :=
  let ⟨D, hD, h⟩ := h; ⟨D, hD, h.trans (by simp only [Guard.not]; cases g.pos <;> simp)⟩

theorem Decides.congr {P' : Prop} (h : g.Decides td ta T N C P) (e : P ↔ P') : g.Decides td ta T N C P' := propext e ▸ h

public theorem decides_false : (const false).Decides td ta T N C False := ⟨C, .nil, by simp [const]⟩

public theorem decides_zero (h : e.Evaluates td ta T N false C v) :
    (zero td ta e).Decides td ta T N C (v % 2 ^ wordBits = 0) := by
  obtain rfl := h.eval
  unfold zero; split
  · exact ⟨C, .nil, by simp [const, Arith.eval]⟩
  · exact ⟨C, .nil, by simp [Arith.eval, ← BitVec.toNat_inj, Nat.mod_eq_of_lt (BitVec.isLt _)]⟩
  · obtain ⟨D, hD, val⟩ := (h.mono td.le_succ).exec_toD td.lt_succ_self
    exact ⟨D, hD.mono (by write_set) le_rfl, by simp [val, ← BitVec.toNat_inj]⟩

public theorem decides_eq (hx : x.Evaluates td ta T N false C v) (hy : y.Evaluates td ta T N false C v') :
    (eq td ta x y).Decides td ta T N C (v = v') := by
  unfold eq; split
  · next hw =>
    rw [Bool.and_eq_true] at hw
    have lx := hx.eval ▸ Arith.eval_lt_of_isWord (C := C) hw.1
    have ly := hy.eval ▸ Arith.eval_lt_of_isWord (C := C) hw.2
    split
    · exact (decides_zero hx).congr (by rw [Nat.mod_eq_of_lt lx, ← hy.eval]; rfl)
    · refine (decides_zero (hx.op .xor hy)).congr ?_
      rw [Nat.mod_eq_of_lt (BitVec.isLt _), Op.eval, BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt lx, Nat.mod_eq_of_lt ly, Nat.xor_eq_zero_iff]
  · obtain ⟨D, hD, val, hr⟩ := hx.exec_addr
    obtain ⟨E, hE, val', -⟩ := ((hy.congr hD.agree).mono (ha := ta.le_succ)).exec_addr
    rw [← hE.agree.eval fun r h e => (Nat.lt_of_succ_le h).not_ge (hr r e)] at val
    exact ⟨E, .seq hD hE, by simp [val, val']⟩

public theorem decides_lt (hx : x.Evaluates td ta T N true C v) (hy : y.Evaluates td ta T N false C v') :
    (lt td ta x y).Decides td ta T N C (v < v') := by
  unfold lt; split
  · next hw =>
    rw [Bool.and_eq_true] at hw
    refine (decides_zero (hx.weaken.op .ult hy)).not.congr ?_
    simp only [← hx.eval, ← hy.eval, Op.eval, Arith.toNat_ofNat_eval hw.1, Arith.toNat_ofNat_eval hw.2]
    split <;> simp [*]
  · exact (decides_eq (hy.sub hx) .zero).not.congr (by simp [Nat.sub_eq_zero_iff_le])

/-- The conditional runs the branch the guard selects; only temporaries have changed. -/
public theorem Decides.ite_around {Ω Ξ α : Type} {Θ : QSig Ω Ξ} {p w} {c₁ c₂ : Code Ω Ξ} {s : Comp Θ α} {Q}
    {s₁ s₂ : Bool} (h : g.Decides td ta T N C P) (hM : .temps td ta ≤ M) (h₁ : s₁ → c₁ = .skip) (h₂ : s₂ → c₂ = .skip)
    (pos : P → ∀ D, ∀ n ≤ g.around T N true s₂, Agree (temps td ta) C D → c₁.Runs Θ p M w D s (after n Q))
    (neg : ¬P → ∀ D, ∀ n ≤ g.around T N false s₁, Agree (temps td ta) C D → c₂.Runs Θ p M w D s (after n Q)) :
    (g.ite c₁ c₂).Runs Θ p M w C s Q := by
  obtain ⟨D, x, h⟩ := h
  have hc := g.le_cost T N
  have hD := x.agree
  refine x.runs hM fun n hn => ?_
  have branch {c c' : Code Ω Ξ} (e : (if g.pos then (c₁, c₂) else (c₂, c₁)) = (c, c')) :
      (g.test.Holds D → c.Runs Θ p M w D s (after g.test.size (after n Q))) ∧ ∀ m ≤ g.test.size,
        (c = .skip → m = 0) → ¬g.test.Holds D → c'.Runs Θ p M w D s (after (g.test.size + m) (after n Q)) := by
    have shift {c : Code Ω Ξ} {m} (h : c.Runs Θ p M w D s (after (n + m) Q)) :
        c.Runs Θ p M w D s (after m (after n Q)) := h.mono fun _ _ _ h => by simpa only [after, Nat.add_assoc] using h
    rw [h]
    simp only [around] at pos neg
    cases hg : g.pos <;> rw [hg] at e pos neg <;> cases e
    · refine ⟨fun h => shift (neg (by simpa using h) D _ (by simp; omega) hD),
        fun m _ hm h => shift (pos (by simpa using h) D _ ?_ hD)⟩
      cases s₂; exacts [by simp; omega, by have := hm (h₂ rfl); simp; omega]
    · refine ⟨fun h => shift (pos (by simpa using h) D _ (by simp; omega) hD),
        fun m _ hm h => shift (neg (by simpa using h) D _ ?_ hD)⟩
      cases s₁; exacts [by simp; omega, by have := hm (h₁ rfl); simp; omega]
  split
  · next e₁ e =>
    exact ((branch e).2 0 (Nat.zero_le _) (fun _ => rfl) (by simp [e₁])).mono
      fun _ _ _ h => by simpa [after, e₁] using h
  · next e _ =>
    by_cases h : g.test.Holds D
    · obtain ⟨a, _, rfl, h'⟩ := ((branch e).1 h).of_skip
      exact .slack (.ifNot_pos h ⟨_, Nat.le_add_right .., h'⟩) fun _ _ _ => id
    · exact .ifNot_neg h ((branch e).2 0 (Nat.zero_le _) (fun _ => rfl) h)
  · next ns e ne =>
    by_cases h : g.test.Holds D
    · exact .ite_pos h ((branch e).1 h)
    · exact .ite_neg h ((branch e).2 1 (by cases hg : g.test <;> simp_all) (fun e => (ns e).elim) h)

public theorem Decides.le_choose {b s₁ s₂ : Bool} {n₁ n₂ : ℕ} (h : g.Decides td ta T N C b) :
    g.around T N b (bif b then s₂ else s₁) + (bif b then n₁ else n₂) ≤ g.choose T N s₁ s₂ n₁ n₂ := by
  obtain ⟨D, -, h⟩ := h
  unfold choose; split
  · next e => cases b <;> cases hg : g.pos <;> simp_all [around]
  · cases b; exacts [le_max_right .., le_max_left ..]

end Guard

end Crypto.Asm
