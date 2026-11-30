/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.ArithLaws
public import Crypto.Asm.Exec
import Crypto.Asm.DivSound
import Crypto.Asm.LogSound

/-! # The code of arithmetic expressions is correct -/

namespace Crypto.Asm

open Prog (Store)

variable {T N td ta d a a' : ℕ} {c : Bool} {C D : Store} {b : Block} {e x y : Arith}

namespace Arith

/-- `f d td ta` puts the low word of `e` into `d`. -/
def ToD (f : ℕ → ℕ → ℕ → Block) (e : Arith) (T N : ℕ) : Prop := ∀ ⦃C d td ta⦄, e.Below td ta →
  e.CheapAt T N false C → d < td →
    ∃ D, (f d td ta).Exec (.data d td ta) T C D N ∧ D.regs d = .ofNat _ (e.eval C)

/-- `f a td ta` puts `e` into `a`. -/
def ToA (f : ℕ → ℕ → ℕ → Block) (e : Arith) (T N : ℕ) : Prop := ∀ ⦃C a td ta⦄, e.Below td ta →
  e.isWord ∨ e.Below td a → e.CheapAt T N false C → a < ta →
    ∃ D, (f a td ta).Exec (.addr a td ta) T C D N ∧ D.aregs a = e.eval C

/-- `f a td ta` adds `e` to `a`. -/
def AddTo (f : ℕ → ℕ → ℕ → Block) (e : Arith) (T N : ℕ) : Prop := ∀ ⦃C a td ta⦄, e.Below td ta →
  e.isWord ∨ e.Below td a → e.CheapAt T N (!e.isWord) C → a < ta →
    ∃ D, (f a td ta).Exec (.addr a td ta) T C D N ∧ D.aregs a = C.aregs a + e.eval C

/-- All three ways compute `e`. -/
structure Gen.Sound (g : Gen) (e : Arith) (T N : ℕ) : Prop where
  toD : ToD g.toD e T N
  toA : ToA g.toA e T N
  addTo : AddTo g.addTo e T N

variable {g gx gy : Gen} {f : ℕ → ℕ → ℕ → Block}

theorem ToD.opnd {f} (hg : ToD f e T N) (h : e.Below td ta) (hb : e.CheapAt T N false C) :
    ∃ D, (wordOperand f td ta e).1.Exec (.temps td ta) T C D N ∧
      (wordOperand f td ta e).2.eval D.regs = .ofNat _ (e.eval C) ∧
      ∀ r, (wordOperand f td ta e).2 = .reg r → r ≤ td := by
  unfold wordOperand; split
  · exact ⟨C, .nil, rfl, nofun⟩
  · exact ⟨C, .nil, by simp [eval], by rintro _ ⟨⟩; exact le_of_lt h⟩
  · obtain ⟨D, hD, e⟩ := hg (h.mono td.le_succ le_rfl) hb td.lt_succ_self
    exact ⟨D, hD.mono (by write_set) le_rfl, e, by rintro _ ⟨⟩; rfl⟩

theorem ToA.addr (hg : ToA g.toA e T N) (h : e.Below td ta) (hb : e.CheapAt T N false C) :
    ∃ D, (g.addr td ta e).1.Exec (.temps td ta) T C D N ∧ (g.addr td ta e).2.eval D.aregs = e.eval C ∧
      ∀ r, (g.addr td ta e).2 = .reg r → r = ta ∨ e = areg r := by
  unfold Gen.addr; split
  · exact ⟨C, .nil, rfl, nofun⟩
  · exact ⟨C, .nil, rfl, by rintro _ ⟨⟩; exact .inr rfl⟩
  · obtain ⟨D, hD, e⟩ := hg (h.mono le_rfl ta.le_succ) (.inr h) hb ta.lt_succ_self
    exact ⟨D, hD.mono (by write_set) le_rfl, e, by rintro _ ⟨⟩; exact .inl rfl⟩

/-- An address operand for `e` that a routine on `a` with temporaries above `ta` does not write. -/
theorem ToA.addr_avoids (hg : ToA g.toA e T N) (h : e.Below td a) (hb : e.CheapAt T N false C) (ha : a < ta) :
    ∃ D, (g.addr td ta e).1.Exec (.temps td ta) T C D N ∧ (g.addr td ta e).2.eval D.aregs = e.eval C ∧
      ∀ r, r = a ∨ ta < r → (g.addr td ta e).2 ≠ .reg r := by
  obtain ⟨D, hD, e, hr⟩ := hg.addr (h.mono le_rfl ha.le) hb
  refine ⟨D, hD, e, fun r h' e => ?_⟩
  obtain rfl | rfl := hr r e
  exacts [by omega, by have : r < a := h; omega]

public theorem toNat_ofNat_eval (h : e.isWord) : (BitVec.ofNat wordBits (e.eval C)).toNat = e.eval C :=
  Nat.mod_eq_of_lt (eval_lt_of_isWord h)

theorem ToD.ofWord (hf : ToD f e T N) (hw : e.isWord) : (Gen.ofWord e f).Sound e T N where
  toD := hf
  toA C a td ta h _ hb ha := by
    obtain ⟨D, hD, v, -⟩ := ToD.opnd hf h hb
    exact ⟨_, .seq_atom hD le_rfl, by simp [v, toNat_ofNat_eval hw]⟩
  addTo C a td ta h _ hb ha := by
    obtain ⟨D, hD, v, -⟩ := ToD.opnd hf h hb.weaken
    have e : D.aregs a = C.aregs a := hD.agree.aregs a ha.not_ge
    exact ⟨_, .seq_atom hD le_rfl, by simp [v, e, -BitVec.toNat_ofNat, toNat_ofNat_eval hw]⟩

theorem exec_addA {b : AOp} (ha : a < ta) (hb : ∀ r, r = a ∨ ta ≤ r → b ≠ .reg r)
    (h : Cheap T (b.eval C.aregs)) (hN : b.eval C.aregs ≤ N) :
    ∃ D, Block.Exec [.addA a b td ta] (.addr a td ta) T C D N ∧ D.aregs a = C.aregs a + b.eval C.aregs :=
  Block.Exec.of_reaches (Macro.reaches_addA ha hb rfl rfl h hN)

theorem CheapAt.eval_le (hb : e.CheapAt T N (!e.isWord) C) (hw : ¬e.isWord) : e.eval C ≤ N :=
  e.eval_le_addend.trans (by simpa [hw] using hb.2)

theorem ToA.ofAddr (hf : ToA f e T N) (hw : ¬e.isWord := by nofun) : (Gen.ofAddr f).Sound e T N where
  toD C d td ta h hb hd := by
    obtain ⟨D, hD, v⟩ := hf (h.mono le_rfl ta.le_succ) (.inr h) hb ta.lt_succ_self
    exact ⟨_, .seq_atom hD le_rfl, by simp [v]⟩
  toA := hf
  addTo C a td ta h _ hb ha := by
    obtain ⟨D, hD, v⟩ := hf (h.mono le_rfl ta.le_succ) (.inr h) hb.weaken ta.lt_succ_self
    have e : D.aregs a = C.aregs a := hD.agree.aregs a (by simp; omega)
    obtain ⟨E, hE, v'⟩ := exec_addA (T := T) (C := D) (td := td) (b := .reg ta) (ha.trans ta.lt_succ_self)
      (by rintro r h ⟨⟩; omega) (by simpa [v] using hb.1.cheap) (by simpa [v] using hb.eval_le hw)
    exact ⟨E, .seq hD hE, by simpa [v, e] using v'⟩

theorem ToA.ofMacro {m : ℕ → AOp → ℕ → ℕ → Macro} (hx : ToA gx.toA x T N) (hw : ¬e.isWord)
    (below : ∀ {td ta}, e.Below td ta → x.Below td ta)
    (bounded : ∀ {C}, e.CheapAt T N false C → x.CheapAt T N false C)
    (hm : ∀ {C D a b td ta}, e.CheapAt T N false C → a < ta → b ≠ .reg a → b ≠ .reg ta → b.eval D.aregs = x.eval C →
      (m a b td ta).body.Reaches (.addr a td ta) D fun E n => E.aregs a = e.eval C ∧ n ≤ (m a b td ta).cost T N) :
    (gx.ofMacro x m).Sound e T N := by
  refine ToA.ofAddr (fun C a td ta _ h hb ha => ?_) hw
  obtain ⟨D, hD, v, hr⟩ := hx.addr_avoids (below (h.resolve_left hw)) (bounded hb) ha
  obtain ⟨E, hE, v'⟩ := Block.Exec.of_reaches (hm (td := td) hb (ha.trans ta.lt_succ_self) (hr _ (.inl rfl))
    (hr _ (.inr ta.lt_succ_self)) v)
  exact ⟨E, .seq hD hE, v'⟩

/-- Two data operands, in registers below `td + 2`. -/
theorem ToD.opnds (hx : ToD gx.toD x T N) (hy : ToD gy.toD y T N) (h : x.Below td ta ∧ y.Below td ta)
    (hb : x.CheapAt T N false C ∧ y.CheapAt T N false C) :
    ∃ D, ((gx.opnd td ta x).1 ++ (gy.opnd (td + 1) ta y).1).Exec (.temps td ta) T C D N ∧
      (gx.opnd td ta x).2.eval D.regs = .ofNat _ (x.eval C) ∧
      (gy.opnd (td + 1) ta y).2.eval D.regs = .ofNat _ (y.eval C) ∧
      (gx.opnd td ta x).2 ≠ .reg (td + 2) ∧ (gy.opnd (td + 1) ta y).2 ≠ .reg (td + 2) := by
  obtain ⟨D, hD, v, hr⟩ := hx.opnd h.1 hb.1
  obtain ⟨E, hE, v', hr'⟩ := hy.opnd (h.2.mono td.le_succ le_rfl) (hb.2.congr h.2 hD.agree)
  refine ⟨E, .seq hD hE, v ▸ ?_, eval_congr h.2 hD.agree ▸ v',
    fun e => by have := hr _ e; omega, fun e => by have := hr' _ e; omega⟩
  generalize (gx.opnd td ta x).2 = o at hr
  cases o; exacts [hE.agree.regs _ (by have := hr _ rfl; simp; omega), rfl]

theorem ToD.binop {f : Op} (hx : ToD gx.toD x T N) (hy : ToD gy.toD y T N)
    (below : ∀ {td ta}, e.Below td ta → x.Below td ta ∧ y.Below td ta)
    (bounded : ∀ {C}, e.CheapAt T N false C → x.CheapAt T N false C ∧ y.CheapAt T N false C)
    (val : ∀ C, f.eval (.ofNat _ (x.eval C)) (.ofNat _ (y.eval C)) = .ofNat _ (e.eval C)) :
    ToD (binop f x y gx gy) e T N := fun C d td ta h hb hd => by
  obtain ⟨D, hD, v, v', -⟩ := hx.opnds hy (below h) (bounded hb)
  exact ⟨_, .seq_atom hD le_rfl, by simp [v, v', val]⟩

theorem Gen.Sound.subFrom (hg : g.Sound e T N) (h : e.Below td ta) (h' : e.isWord ∨ e.Below td a)
    (hb : e.CheapAt T N (!e.isWord) C) (ha : a < ta) :
    ∃ D, (g.subFrom e a td ta).Exec (.addr a td ta) T C D N ∧ D.aregs a = C.aregs a - e.eval C := by
  unfold Gen.subFrom; split
  · next hw =>
    obtain ⟨D, hD, v, -⟩ := hg.toD.opnd h hb.weaken
    have e : D.aregs a = C.aregs a := hD.agree.aregs a ha.not_ge
    exact ⟨_, .seq_atom hD le_rfl, by simp [v, e, -BitVec.toNat_ofNat, toNat_ofNat_eval hw]⟩
  · next hw =>
    obtain ⟨D, hD, v, hr⟩ := hg.toA.addr_avoids (h'.resolve_left hw) hb.weaken ha
    obtain ⟨E, hE, v'⟩ := Block.Exec.of_reaches <| Macro.reaches_subA (td := td)
      (ha.trans ta.lt_succ_self) hr (hD.agree.aregs a ha.not_ge) v hb.1.cheap (hb.eval_le hw)
    exact ⟨E, .seq hD hE, v'⟩

theorem Gen.Sound.mulAdd (hx : gx.Sound x T N) (hy : gy.Sound y T N) : AddTo (mulAdd x y gx gy) (mul x y) T N := by
  intro C a td ta h h' hb ha
  have hN := hb.2; simp only [addend, max_le_iff] at hN
  have bx : x.CheapAt T N false C := CheapAt.weaken ⟨hb.1.1, hN.2.1⟩
  have hb' : y.CheapAt T N false C := CheapAt.weaken ⟨hb.1.2.1, hN.2.2⟩
  unfold Arith.mulAdd; split
  · next hw =>
    rw [Bool.and_eq_true] at hw
    obtain ⟨D, hD, v, v', hr⟩ := hx.toD.opnds hy.toD h ⟨bx, hb'⟩
    obtain ⟨E, hE, v''⟩ := Block.Exec.of_reaches (T := T) (K := N) (m := .mulAddD _ _ _ _) <| (Macro.reaches_mulAddWords
      (ta := ta) (B := (mul x y).eval C) hr.1 hr.2 (hD.agree.aregs a ha.not_ge)
      (by rw [v, v', toNat_ofNat_eval hw.1, toNat_ofNat_eval hw.2]; rfl)).mono
      fun _ _ h' => ⟨h'.1, h'.2.trans <| by have := (hb.1.cheap.min hN.1).div_le; simp only [Macro.cost]; gcongr⟩
    exact ⟨E, .seq hD hE, v''⟩
  · replace h' := h'.resolve_left nofun
    obtain ⟨D, hD, v, hr⟩ := hx.toA.addr_avoids h'.1 bx ha
    obtain ⟨E, hE, v', hr'⟩ := hy.toA.addr_avoids h'.2 (hb'.congr h.2 hD.agree) (ha.trans ta.lt_succ_self)
    obtain ⟨F, hF, v''⟩ := Block.Exec.of_reaches (m := .mulAddA _ _ _ _ _) <| Macro.reaches_mulAdd (td := td)
      (ta := ta + 2) (by omega) (fun r h => hr r (by simp at h; omega)) hr'
      ((hE.agree.aregs a (by simp; omega)).trans (hD.agree.aregs a ha.not_ge))
      ((hE.agree.eval fun r h => hr r (.inr h)).trans v) (v'.trans (eval_congr h.2 hD.agree)) bx.1.cheap hb'.1.cheap
      hb.1.cheap (max_le hN.1 (max_le (x.eval_le_addend.trans hN.2.1) (y.eval_le_addend.trans hN.2.2)))
    exact ⟨F, .seq (.seq (M := .temps td ta) hD hE) hF, v''⟩

/-- A block that writes `a` and temporaries keeps the value of what does not read `a`. -/
theorem Below.keeps (h : e.Below td a) (ha : a < ta) (hD : b.Exec (.addr a td ta) T C D N) (hb : e.CheapAt T N c C) :
    e.eval D = e.eval C ∧ e.CheapAt T N c D :=
  ⟨eval_congr h (hD.agree.mono (by write_set)), hb.congr h (hD.agree.mono (by write_set))⟩

theorem Gen.Sound.toA_add (hx : gx.Sound x T N) (hy : gy.Sound y T N) (h : x.Below td a ∧ y.Below td a)
    (hb : x.CheapAt T N false C ∧ y.CheapAt T N (!y.isWord) C) (ha : a < ta) :
    ∃ D, (gx.toA a td ta ++ gy.addTo a td ta).Exec (.addr a td ta) T C D N ∧ D.aregs a = x.eval C + y.eval C := by
  obtain ⟨D, hD, v⟩ := hx.toA (h.1.mono le_rfl ha.le) (.inr h.1) hb.1 ha
  obtain ⟨e, hb'⟩ := h.2.keeps ha hD hb.2
  obtain ⟨E, hE, v'⟩ := hy.addTo (h.2.mono le_rfl ha.le) (.inr h.2) hb' ha
  exact ⟨E, hD.append hE, v ▸ e ▸ v'⟩

theorem sound_add (hx : x.gen.Sound x T N) (hy : y.gen.Sound y T N) : (add x y).gen.Sound (add x y) T N := by
  have parts {c C} (h : (add x y).CheapAt T N c C) c' : x.CheapAt T N c C ∧ y.CheapAt T N c' C :=
    ⟨⟨h.1.1, (Nat.le_add_right ..).trans h.2⟩, h.1.2.1, (y.addend_le_true _).trans ((Nat.le_add_left ..).trans h.2)⟩
  refine ⟨hx.toD.binop hy.toD id (parts · _) fun _ => (BitVec.ofNat_add ..).symm,
    fun C a td ta _ h hb ha => ?_, fun C a td ta h h' hb ha => ?_⟩
  · replace h := h.resolve_left nofun
    simp only [gen, eval]; split
    exacts [Nat.add_comm .. ▸ hy.toA_add hx h.symm ⟨(parts hb _).2, by simpa [*] using (parts hb true).1⟩ ha,
      hx.toA_add hy h (parts hb _) ha]
  · replace h' := h'.resolve_left nofun
    obtain ⟨D, hD, v⟩ := hx.addTo h.1 (.inr h'.1) (parts hb true).1.of_true ha
    obtain ⟨e, hb'⟩ := h'.2.keeps ha hD (parts hb _).2
    obtain ⟨E, hE, v'⟩ := hy.addTo h.2 (.inr h'.2) hb' ha
    exact ⟨E, hD.append hE, by rw [v', v, e, Nat.add_assoc]; rfl⟩

theorem sound_mul (hx : x.gen.Sound x T N) (hy : y.gen.Sound y T N) : (mul x y).gen.Sound (mul x y) T N := by
  refine ⟨hx.toD.binop hy.toD id (fun h => ⟨CheapAt.weaken ⟨h.1.1, le_of_max_le_left (le_of_max_le_right h.2)⟩,
    CheapAt.weaken ⟨h.1.2.1, le_of_max_le_right (le_of_max_le_right h.2)⟩⟩) fun _ => (BitVec.ofNat_mul ..).symm,
    fun C a td ta h h' hb ha => ?_, hx.mulAdd hy⟩
  have hD : Block.Exec [.atom (.aset a (.lit 0))] (.addr a td ta) T C _ N := .atom (by simp) le_rfl
  obtain ⟨e, hb'⟩ := (h'.resolve_left nofun).keeps ha hD hb
  obtain ⟨E, hE, v⟩ := hx.mulAdd hy h h' ⟨hb'.1, hb'.2⟩ ha
  exact ⟨E, hD.append hE, by rw [v, e]; simp⟩

theorem sound_sub (hx : x.gen.Sound x T N) (hy : y.gen.Sound y T N) : (sub x y).gen.Sound (sub x y) T N := by
  refine ToA.ofAddr fun C a td ta h h' hb ha => ?_
  replace h' := h'.resolve_left nofun
  obtain ⟨D, hD, v⟩ := hx.toA h.1 (.inr h'.1) ⟨hb.1.1, le_of_max_le_left hb.2⟩ ha
  obtain ⟨e, hb'⟩ := h'.2.keeps ha hD (CheapAt.of_true ⟨hb.1.2, le_of_max_le_right hb.2⟩)
  obtain ⟨E, hE, v'⟩ := hy.subFrom h.2 (.inr h'.2) hb' ha
  exact ⟨E, hD.append hE, by rw [v', v, e, eval]⟩

theorem sound_gen (e : Arith) : e.gen.Sound e T N := by
  induction e with
  | lit n =>
    have toD : ToD (fun d _ _ => [.atom (.mov d (.lit (.ofNat _ n)))]) (lit n) T N :=
      fun _ _ _ _ _ _ _ => ⟨_, .atom (by simp) le_rfl, by simp [eval]⟩
    unfold gen; split
    · exact toD.ofWord (decide_eq_true ‹_›)
    · exact ⟨toD, fun _ _ _ _ _ _ hb _ => ⟨_, .atom (by simp) (Nat.add_le_add_left (awt_le_of_cheap hb.1) 1),
        by simp [eval]⟩, fun _ _ _ _ _ _ hb ha => exec_addA ha (by simp) hb.1 (hb.eval_le (by simp [isWord, *]))⟩
  | reg r =>
    refine ToD.ofWord (fun C d _ _ _ _ _ => ?_) rfl
    split
    exacts [⟨C, .nil, by simp [eval, *]⟩, ⟨_, .atom (by simp) le_rfl, by simp [eval]⟩]
  | areg r =>
    exact ⟨fun _ _ _ _ _ _ _ => ⟨_, .atom (by simp) le_rfl, by simp [eval]⟩,
      fun _ _ _ _ _ _ hb _ => ⟨_, .atom (by simp) (Nat.add_le_add_left (awt_le_of_cheap hb.1) 1), by simp [eval]⟩,
      fun _ a _ _ h h' hb ha => exec_addA ha
        (by have : r < a := h'.resolve_left nofun; have : r < _ := h; rintro _ h ⟨⟩; omega) hb.1 hb.2⟩
  | ld x ih =>
    refine ToD.ofWord (fun C d td ta h hb _ => ?_) rfl
    obtain ⟨D, hD, v, -⟩ := ih.toA.addr h ⟨hb.1, le_of_max_le_right hb.2⟩
    exact ⟨_, .seq_atom hD le_rfl, by simp [eval, v, hD.agree.mem _ id]⟩
  | op f x y ihx ihy =>
    exact (ihx.toD.binop (e := op f x y) ihy.toD id (fun h => ⟨⟨h.1.1, le_of_max_le_left (le_of_max_le_right h.2)⟩,
      h.1.2, le_of_max_le_right (le_of_max_le_right h.2)⟩) fun _ => by simp [eval]).ofWord rfl
  | low x ih => exact ToD.ofWord (fun C d td ta h hb hd => by
      simpa only [eval, ← BitVec.toNat_ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq] using
        ih.toD h ⟨hb.1, le_of_max_le_right hb.2⟩ hd) rfl
  | add _ _ ihx ihy => exact sound_add ihx ihy
  | mul _ _ ihx ihy => exact sound_mul ihx ihy
  | sub _ _ ihx ihy => exact sound_sub ihx ihy
  | div x k ih =>
    rw [gen]; split
    · exact ToA.ofAddr fun _ _ _ _ _ _ _ _ => ⟨_, .atom (by simp) le_rfl, by simp [eval, *]⟩
    · exact ih.toA.ofMacro nofun id (fun h => CheapAt.weaken ⟨h.1.1, le_of_max_le_right h.2⟩) fun hb ha h h' v =>
        Macro.reaches_div (by omega) ha h h' v hb.1.2 hb.1.1.cheap ((max_le_max_left _ x.eval_le_addend).trans hb.2)
  | log2 x ih =>
    exact ih.toA.ofMacro nofun id (fun h => CheapAt.weaken ⟨h.1, h.2⟩) fun hb ha _ _ v =>
      Macro.reaches_log2 ha v (Bounded.cheap (e := x) hb.1) (x.eval_le_addend.trans hb.2)
  | nextPow2 x ih =>
    exact ih.toA.ofMacro nofun id (fun h => CheapAt.weaken ⟨h.1.1, le_of_max_le_right h.2⟩) fun hb ha _ _ v =>
      Macro.reaches_nextPow2 ha v hb.1.2 (le_of_max_le_left hb.2)

theorem exec_assignA (h : e.Below td ta) (hb : e.CheapAt T N false C) (ha : a < ta) :
    ∃ D, (e.assignA a td ta).Exec (.addr a td ta) T C D N ∧ D.aregs a = e.eval C := by
  have general : ∃ D, Block.Exec (if e.isWord then e.toA a td ta else (e.addr td ta).1 ++
      [.atom (.acopy a (e.addr td ta).2)]) (.addr a td ta) T C D N ∧ D.aregs a = e.eval C := by
    split
    · exact (sound_gen e).toA h (.inl ‹_›) hb ha
    · obtain ⟨D, hD, v, -⟩ := (sound_gen e).toA.addr h hb
      exact ⟨_, .seq_atom hD (by
        simpa [Macro.cost, v] using awt_le_of_cheap hb.1.cheap), by simp [v]⟩
  simp only [assignA]
  generalize (if e.isWord then _ else _) = g at general ⊢
  split
  · split; swap; · exact general
    obtain ⟨rfl, hw⟩ := ‹_ ∧ _›
    exact (sound_gen _).addTo h.2 (.inl hw) (CheapAt.of_true ⟨hb.1.2.1, (Nat.le_add_left ..).trans hb.2⟩) ha
  · split; swap; · exact general
    obtain ⟨rfl, hw⟩ := ‹_ ∧ _›
    exact (sound_gen _).subFrom h.2 (.inl hw) (CheapAt.of_true ⟨hb.1.2, le_of_max_le_right hb.2⟩) ha
  · exact general

namespace Evaluates

variable {v : ℕ}

section
variable (h : Evaluates e td ta T N false C v)
include h

public theorem exec_toD (hd : d < td) :
    ∃ D, (e.toD d td ta).Exec (.data d td ta) T C D N ∧ D.regs d = .ofNat _ v :=
  h.eval ▸ (sound_gen e).toD h.below h.toCheapAt hd

public theorem exec_assignA (ha : a < ta) : ∃ D, (e.assignA a td ta).Exec (.addr a td ta) T C D N ∧ D.aregs a = v :=
  h.eval ▸ Arith.exec_assignA h.below h.toCheapAt ha

public theorem exec_opnd : ∃ D, (e.opnd td ta).1.Exec (.temps td ta) T C D N ∧
    (e.opnd td ta).2.eval D.regs = .ofNat _ v ∧ ∀ r, (e.opnd td ta).2 = .reg r → r ≤ td :=
  h.eval ▸ (sound_gen e).toD.opnd h.below h.toCheapAt

public theorem exec_addr : ∃ D, (e.addr td ta).1.Exec (.temps td ta) T C D N ∧ (e.addr td ta).2.eval D.aregs = v ∧
    ∀ r, (e.addr td ta).2 = .reg r → r ≤ ta :=
  have ⟨D, hD, val, hr⟩ := (sound_gen e).toA.addr h.below h.toCheapAt
  ⟨D, hD, val.trans h.eval, fun r e => (hr r e).elim le_of_eq fun e => by subst e; exact le_of_lt h.below⟩

end

/-! The register `a` is not read. -/

variable (ha' : a' ≤ a) (ha : a < ta)
include ha' ha

public theorem exec_toA (h : Evaluates e td a' T N false C v) :
    ∃ D, (e.toA a td ta).Exec (.addr a td ta) T C D N ∧ D.aregs a = v :=
  h.eval ▸ (sound_gen e).toA (h.below.mono le_rfl (ha'.trans ha.le)) (.inr (h.below.mono le_rfl ha')) h.toCheapAt ha

public theorem exec_addTo (h : Evaluates e td a' T N true C v) :
    ∃ D, (e.addTo a td ta).Exec (.addr a td ta) T C D N ∧ D.aregs a = C.aregs a + v :=
  h.eval ▸ (sound_gen e).addTo (h.below.mono le_rfl (ha'.trans ha.le)) (.inr (h.below.mono le_rfl ha'))
    h.toCheapAt.of_true ha

public theorem exec_subFrom (h : Evaluates e td a' T N true C v) :
    ∃ D, (e.subFrom a td ta).Exec (.addr a td ta) T C D N ∧ D.aregs a = C.aregs a - v :=
  h.eval ▸ (sound_gen e).subFrom (h.below.mono le_rfl (ha'.trans ha.le)) (.inr (h.below.mono le_rfl ha'))
    h.toCheapAt.of_true ha

end Evaluates

end Arith

end Crypto.Asm
