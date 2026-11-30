/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.Exec
import CryptoMeta.IndexBound

/-! # Addition, subtraction and multiplication of addresses are correct -/

namespace Crypto.Asm

open Prog (Store)
open Code Code.Reaches WriteSet

variable {M : WriteSet} {T N a t td ta A B K : ℕ} {b c : AOp} {C : Store}

namespace Macro

attribute [local simp] wordBits eval_update
attribute [-simp] Nat.reducePow

public theorem half_mod : 9223372036854775808 % 2 ^ 64 = 2 ^ 63 := rfl

attribute [local simp] half_mod

public theorem ne_add (h : a < ta) (k : ℕ) : a ≠ ta + k := (Nat.lt_add_right k h).ne

theorem reaches_addBase (ha : a ∈ M.aregs) :
    Reaches M (addBase a) C fun D n => D = C.setAddr a (C.aregs a + 2 ^ 64) ∧ n = 2 := by
  refine atom_seq ha (.atom ha ?_)
  simp [Store.setAddr, Nat.add_assoc, show 2 ^ 63 + 2 ^ 63 = 2 ^ 64 from rfl]

/-- `I i` holds after `i` rounds of `c`, whatever the counter. -/
public theorem reaches_timesHigh {c : Code Empty Empty} {k : ℕ} (I : ℕ → Store → Prop) (ht : t ∈ M.aregs)
    (count : C.aregs t = B % 2 ^ 64) (start : I 0 C) (val : ∀ i D, I i D → b.eval D.aregs = B)
    (round : ∀ i < B / 2 ^ 64, ∀ D v, I i D →
      Reaches M c (D.setAddr t v) fun E n => I (i + 1) E ∧ E.aregs t = v ∧ n ≤ k) :
    Reaches M (timesHigh t b c) C fun D n => I (B / 2 ^ 64) D ∧ n ≤ B / 2 ^ 64 * (4 + k) + 1 := by
  refine whileNot (fun i D n => I i D ∧ D.aregs t = B % 2 ^ 64 + i * 2 ^ 64 ∧ n ≤ i * (4 + k)) _
    ⟨start, by omega, by index_bound⟩ (fun i hi D n ⟨hI, e, hn⟩ => ⟨by simp [val i D hI, e]; omega, ?_⟩)
    fun D n ⟨hI, e, hn⟩ => ⟨by simp [val _ D hI, e]; omega, hI, Nat.succ_le_succ hn⟩
  refine seq ((reaches_addBase ht).mono ?_)
  rintro _ m ⟨rfl, rfl⟩
  exact (round i hi D _ hI).mono fun E m' ⟨h₁, h₂, h₃⟩ =>
    ⟨h₁, by index_bound, by simp only [Test.size, Nat.add_mul i]; index_bound⟩

theorem reaches_add (ha : a < ta) (hb : ∀ r ∈ insert a (Set.Ici ta), b ≠ .reg r) (eA : C.aregs a = A)
    (eB : b.eval C.aregs = B) : Reaches (.addr a td ta) (add a b td ta) C fun D n =>
      D.aregs a = A + B ∧ n ≤ 4 + 6 * (B / 2 ^ 64) := by
  have ba := hb a (by simp); have bt := hb ta (by simp)
  refine atom_seq (by simp) <| atom_seq (by simp) <| atom_seq (by simp) <| (reaches_timesHigh (B := B)
    (k := 2) (fun i D => D.aregs a = A + B % 2 ^ 64 + i * 2 ^ 64 ∧ b.eval D.aregs = B) (by simp)
    (by simp [eB]) (by simp [ha.ne, *]) (fun _ _ h => h.2) fun i hi D v ⟨h₁, h₂⟩ =>
      (reaches_addBase (by simp)).mono ?_).mono ?_
  · rintro _ n ⟨rfl, hn⟩
    exact ⟨⟨by simp [ha.ne]; index_bound, by simp [*]⟩, by simp [ha.ne'], hn.le⟩
  · rintro D n ⟨⟨h₃, _⟩, hn⟩
    simp [eA, eB] at hn ⊢; grind

theorem reaches_sub (ha : a < ta) (hb : ∀ r ∈ insert a (Set.Ici ta), b ≠ .reg r) (eA : C.aregs a = A)
    (eB : b.eval C.aregs = B) : Reaches (.addr a td ta) (sub a b td ta) C fun D n =>
      D.aregs a = A - B ∧ n ≤ 4 + 6 * (B / 2 ^ 64) := by
  have ba := hb a (by simp); have bt := hb ta (by simp)
  refine atom_seq (by simp) <| atom_seq (by simp) <| atom_seq (by simp) <| (reaches_timesHigh (B := B)
    (k := 2) (fun i D => D.aregs a = A - B % 2 ^ 64 - i * 2 ^ 64 ∧ b.eval D.aregs = B) (by simp)
    (by simp [eB]) (by simp [ha.ne, *]) (fun _ _ h => h.2) fun i hi D v ⟨h₁, h₂⟩ =>
      atom_seq (by simp) (.atom (by simp) ?_)).mono ?_
  · simp [ha.ne, ha.ne', ba, bt, h₂]; index_bound
  · rintro D n ⟨⟨h₃, _⟩, hn⟩
    simp [eA, eB] at hn ⊢; grind

theorem reaches_inWords {u : DOp → Atom} {n : ℕ} (I : ℕ → Store → Prop) (start : I n C)
    (step : ∀ m x D, x ≤ m → x < 2 ^ 64 → I m D → (u (.lit (.ofNat _ x))).WritesInside M D ∧
      I (m - x) ((u (.lit (.ofNat _ x))).act D) ∧ (u (.lit (.ofNat _ x))).steps D = 1) :
    Reaches M (inWords u n) C fun D k => I 0 D ∧ k ≤ n / maxWord + 1 := by
  have e := Nat.div_add_mod n maxWord
  have lt : n % maxWord < 2 ^ 64 := (Nat.mod_lt _ (by decide)).trans (by decide)
  unfold inWords
  generalize n / maxWord = q, n % maxWord = r at *
  induction q generalizing n C with
  | zero => have := step n r C (by omega) lt start; exact .atom this.1 ⟨(show n - r = 0 by omega) ▸ this.2.1, by omega⟩
  | succ q ih =>
    rw [Nat.mul_succ] at e
    have := step n maxWord C (by omega) (by decide) start
    exact atom_seq this.1 ((ih this.2.1 (by index_bound)).mono fun _ _ h => ⟨h.1, by omega⟩)

theorem reaches_orInWords {u : DOp → Atom} {c : Code Empty Empty} {P : Store → Prop} (eB : b.eval C.aregs = B)
    (hB : Cheap N B) (lit : Reaches M (inWords u B) C fun D k => P D ∧ k ≤ B / maxWord + 1)
    (other : Reaches M c C fun D k => P D ∧ k ≤ 4 + 6 * (B / 2 ^ 64)) :
    Reaches M (orInWords u c b) C fun D k => P D ∧ k ≤ addSteps N b := by
  have := hB.div_le
  cases b with
  | reg => exact other.mono fun _ _ h => ⟨h.1, h.2.trans (by rw [addSteps]; gcongr)⟩
  | lit n =>
    cases eB
    rw [orInWords, addSteps]; split
    · rwa [Nat.min_eq_left (a := n) (b := max N (2 ^ 64)) (hB.elim le_max_of_le_left fun h => le_max_of_le_right h.le)]
    · exact other.mono fun _ _ h => ⟨h.1, h.2.trans (by simp at this ⊢; index_bound)⟩

public theorem reaches_addA (ha : a < ta) (hb : ∀ r ∈ insert a (Set.Ici ta), b ≠ .reg r) (eA : C.aregs a = A)
    (eB : b.eval C.aregs = B) (hB : Cheap T B) (hN : B ≤ N) :
    Reaches (.addr a td ta) (addA a b td ta).body C fun D n => D.aregs a = A + B ∧ n ≤ (addA a b td ta).cost T N :=
  reaches_orInWords eB (hB.min hN) (reaches_inWords (fun m D => D.aregs a + m = A + B) (by rw [eA])
    fun m x D _ hx hD => by simp [Nat.mod_eq_of_lt hx]; index_bound) (reaches_add ha hb eA eB)

public theorem reaches_subA (ha : a < ta) (hb : ∀ r ∈ insert a (Set.Ici ta), b ≠ .reg r) (eA : C.aregs a = A)
    (eB : b.eval C.aregs = B) (hB : Cheap T B) (hN : B ≤ N) :
    Reaches (.addr a td ta) (subA a b td ta).body C fun D n => D.aregs a = A - B ∧ n ≤ (subA a b td ta).cost T N :=
  reaches_orInWords eB (hB.min hN) ((reaches_inWords (fun m D => m ≤ B ∧ D.aregs a = A - (B - m)) (by simp [eA])
    fun m x D _ hx hD => by simp [Nat.mod_eq_of_lt hx]; index_bound).mono fun _ _ h => ⟨h.1.2, h.2⟩)
    (reaches_sub ha hb eA eB)

public theorem reaches_mulAddWords {x y : DOp} (hx : x ≠ .reg td) (hy : y ≠ .reg td) (eA : C.aregs a = A)
    (eB : (x.eval C.regs).toNat * (y.eval C.regs).toNat = B) :
    Reaches (.addr a td ta) (mulAddWords a x y td) C fun D n => D.aregs a = A + B ∧ n ≤ 4 + 5 * (B / 2 ^ 64) := by
  have lt : B < 2 ^ 64 * 2 ^ 64 := eB ▸ Nat.mul_lt_mul'' (BitVec.isLt _) (BitVec.isLt _)
  refine atom_seq (by simp) <| atom_seq (by simp) <| atom_seq (by simp) <| whileNot (fun i D n =>
    D.aregs a = A + B % 2 ^ 64 + i * 2 ^ 64 ∧ (D.regs td).toNat = B / 2 ^ 64 - i ∧ n ≤ i * 5)
    (B / 2 ^ 64) (by simp [Op.eval, *]; index_bound) (fun i hi D n ⟨h₁, h₂, hn⟩ =>
      ⟨fun h => by simp [show D.regs td = 0 from h] at h₂; index_bound,
        atom_seq (by simp) <| (reaches_addBase (by simp)).mono ?_⟩)
    fun D n ⟨h₁, h₂, hn⟩ => ⟨BitVec.eq_of_toNat_eq (by simpa using h₂), ?_⟩
  · rintro _ m ⟨rfl, hm⟩
    simp [Op.eval, BitVec.toNat_sub, Nat.add_mul i]; index_bound
  · simp [Op.eval, eA, eB] at *; grind

public theorem reaches_addShifted (ha : a < ta) (hb : ∀ r ∈ insert a (Set.Ici ta), b ≠ .reg r) (eA : C.aregs a = A)
    (eB : b.eval C.aregs = B) : Reaches (.addr a td ta) (addShifted a b ta) C
      fun D n => D.regs = C.regs ∧ D.aregs a = A + B * 2 ^ 64 ∧ n ≤ 2 + 5 * B := by
  have ba := hb a (by simp); have bt := hb ta (by simp)
  refine atom_seq (by simp) <| whileNot (fun i D n => D.regs = C.regs ∧ D.aregs a = A + i * 2 ^ 64 ∧
    D.aregs ta = i ∧ b.eval D.aregs = B ∧ n ≤ i * 5) B (by simp [ha.ne, *])
    (fun i hi D n ⟨h₀, h₁, h₂, h₃, hn⟩ => ⟨by simp [*]; index_bound, atom_seq (by simp) <|
      (reaches_addBase (by simp)).mono ?_⟩)
    fun D n ⟨h₀, h₁, h₂, h₃, hn⟩ => ⟨by simp [*], by simp [*]; grind⟩
  rintro _ m ⟨rfl, hm⟩
  simp [ha.ne, ha.ne', ba, bt, h₀, h₁, h₂, h₃, Nat.add_mul i]; index_bound

theorem eval_addr {D : Store} (h : Agree (addr a td ta).cells C D) (hb : ∀ r ∈ insert a (Set.Ici ta), b ≠ .reg r) :
    b.eval D.aregs = b.eval C.aregs :=
  h.eval fun r hr => hb r (by simpa using hr)

/-- `a := a + b / 2^64 * c * 2^64` -/
theorem reaches_timesHigh_addShifted {t' : ℕ} (ha : a < ta) (ht : ta < t')
    (hb : ∀ r ∈ insert a (Set.Ici ta), b ≠ .reg r) (ct : c ≠ .reg ta) (hc : ∀ r ∈ insert a (Set.Ici t'), c ≠ .reg r)
    (eA : C.aregs a = A) (eB : b.eval C.aregs = B) (eK : c.eval C.aregs = K) (count : C.aregs ta = B % 2 ^ 64) :
    Reaches (.addr a td ta) (timesHigh ta b (addShifted a c t')) C fun D n => D.regs = C.regs ∧
      D.aregs a = A + B / 2 ^ 64 * K * 2 ^ 64 ∧ n ≤ 1 + 6 * (B / 2 ^ 64) + 5 * (B / 2 ^ 64 * K) := by
  refine (reaches_timesHigh (k := 2 + 5 * K) (fun i D => D.regs = C.regs ∧
    D.aregs a = A + i * K * 2 ^ 64 ∧ b.eval D.aregs = B ∧ c.eval D.aregs = K) (by simp) count (by simp [*])
    (fun _ _ h => h.2.2.1) ?_).mono fun D n h => ⟨h.1.1, h.1.2.1, h.2.trans_eq (by ring)⟩
  rintro i - D v ⟨g₀, g₁, g₂, g₃⟩
  refine .use (reaches_addShifted (td := td) (A := A + i * K * 2 ^ 64) (B := K) (by omega) hc
    (by simp [ha.ne, g₁]) (by simp [ct, g₃])) (addr_le (ht := ht.le)) fun E n ⟨k₀, k₁, k₂⟩ f =>
      ⟨⟨k₀.trans g₀, k₁.trans (by ring), ?_,
      by simp [eval_addr f hc, ct, g₃]⟩, by simp [f.aregs ta (by simp; omega)], k₂⟩
  simp [eval_addr f fun r hr => hb r (hr.imp_right ht.le.trans), hb ta (by simp), g₂]

public theorem reaches_mulAdd (ha : a < ta) (hb : ∀ r ∈ insert a (Set.Ici ta), b ≠ .reg r)
    (hc : ∀ r ∈ insert a (Set.Ici ta), c ≠ .reg r) (eA : C.aregs a = A) (eB : b.eval C.aregs = B)
    (eK : c.eval C.aregs = K) (hB : Cheap T B) (hK : Cheap T K) (h : Cheap T (B * K))
    (hN : max (B * K) (max B K) ≤ N) : Reaches (.addr a td ta) (mulAdd a b c td ta) C fun D n =>
      D.aregs a = A + B * K ∧ n ≤ 11 + 17 * (min T N / 2 ^ 64) := by
  simp only [max_le_iff] at hN
  have prod : B * K = B % 2 ^ 64 * (K % 2 ^ 64) + B / 2 ^ 64 * K * 2 ^ 64 + K / 2 ^ 64 * (B % 2 ^ 64) * 2 ^ 64 := by
    have := Nat.mod_add_div B (2 ^ 64); have := Nat.mod_add_div K (2 ^ 64); grind
  have ct := hc ta (by simp); have ct' := hc (ta + 1) (by simp)
  refine atom_seq (by simp) <| atom_seq (by simp) <| seq <| .use (reaches_mulAddWords (ta := ta) (A := A)
    (B := B % 2 ^ 64 * (K % 2 ^ 64)) (by simp) (by simp) eA (by simp [eB, eK])) addr_le ?_
  rintro D₁ n₁ ⟨v₁, c₁⟩ f₁
  have r₁ : (D₁.regs td).toNat = B % 2 ^ 64 := by simp [f₁.regs td, eB]
  have r₂ : (D₁.regs (td + 1)).toNat = K % 2 ^ 64 := by simp [f₁.regs (td + 1), eK]
  refine atom_seq (by simp) <| seq <| .use (reaches_timesHigh_addShifted (td := td)
    (A := A + B % 2 ^ 64 * (K % 2 ^ 64)) (B := B) (K := K) ha (by omega) hb ct
    (fun r hr => hc r (hr.imp_right Nat.le_of_succ_le)) (by simpa [ha.ne] using v₁)
    (by simp [hb ta (by simp), eval_addr f₁ hb, eB]) (by simp [ct, eval_addr f₁ hc, eK]) (by simp [r₁])) le_rfl ?_
  rintro D₂ n₂ ⟨g₂, v₂, c₂⟩ f₂
  refine atom_seq (by simp) <| atom_seq (by simp) <| .mono (reaches_timesHigh_addShifted
    (A := A + B % 2 ^ 64 * (K % 2 ^ 64) + B / 2 ^ 64 * K * 2 ^ 64) (B := K) (K := B % 2 ^ 64) ha (by omega) hc
    (by simp) (by simp [(ne_add ha 1).symm]; omega) (by simp [ha.ne, ne_add ha 1, v₂])
    (by simp [ct, ct', eval_addr f₂ hc, eval_addr f₁ hc, eK]) (by simp [g₂, r₁]) (by simp [g₂, r₂]))
    fun D₃ n₃ ⟨_, v₃, c₃⟩ => ⟨by index_bound, ?_⟩
  have := (hB.min hN.2.1).div_le; have := (hK.min hN.2.2).div_le
  have := (h.min hN.1).div_le
  simp only [Atom.steps]; index_bound

end Macro

end Crypto.Asm
