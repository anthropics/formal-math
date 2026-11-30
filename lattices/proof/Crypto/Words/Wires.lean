/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Foundations
import Crypto.Words.BitVec
import Batteries.Data.BitVec.Lemmas

/-! # Bits on chosen wires

Reading them (`pick`), overwriting them (`setBits`), adding to them (`spread`), flipping one (`flipIf`). -/

namespace Crypto

/-! ## The bits of `pick` -/

theorem getLsbD_pick {m w : ℕ} (ρ : Fin m → Fin w) (v : BitVec w) (k : ℕ) :
    (pick ρ v).getLsbD k = if h : k < m then v.getLsbD (ρ ⟨k, h⟩) else false := by
  unfold pick
  split
  · rw [BitVec.getLsbD_eq_getElem ‹_›, BitVec.getElem_ofFnLE, Fin.getElem_fin, ← BitVec.getLsbD_eq_getElem]
  · exact BitVec.getLsbD_of_ge _ _ (by omega)

public theorem getLsbD_pick_fin {n k : ℕ} (q : Fin k → Fin n) (x : BitVec n) (j : Fin k) :
    (pick q x).getLsbD j = x.getLsbD (q j) := by
  rw [getLsbD_pick, dite_eq_left j.isLt]

/-- A pick's bit is the picked bit. -/
public theorem getElem_pick {k n : ℕ} (q : Fin k → Fin n) (x : BitVec n) (j : Fin k) :
    (pick q x)[(j : ℕ)] = x[(q j : ℕ)] := by
  simp [pick, BitVec.getElem_ofFnLE]

@[inherit_doc getElem_pick]
public theorem getElem_pick' {k n : ℕ} (q : Fin k → Fin n) (x : BitVec n) {j : ℕ} {hj : j < k} :
    (pick q x)[j] = x[(q ⟨j, hj⟩ : ℕ)] := by
  simp [pick]

/-! ## Overwriting -/

/-- `y` with wires `q 0, …, q (k-1)` overwritten by the bits of `u`. -/
@[expose] public def setBits {N k : ℕ} (q : Fin k → Fin N) (u : BitVec k) (y : BitVec N) : BitVec N :=
  .ofFnLE fun p => if h : ∃ j, q j = p then u[Fin.find (fun j => q j = p) h] else y[p]

variable {N k : ℕ}

/-- Reading wires of the zero word reads zero. -/
@[simp] public theorem pick_zero (q : Fin k → Fin N) : pick q (0#N) = 0#k := by
  ext j hj; simp [getElem_pick']

theorem getElem_setBits (q : Fin k → Fin N) (v : BitVec k) (y : BitVec N) (p : Fin N) :
    (setBits q v y)[(p : ℕ)] = if h : ∃ j, q j = p then v[(Fin.find (fun j => q j = p) h : ℕ)] else y[(p : ℕ)] := by
  simp [setBits]

public theorem pick_setBits {q : Fin k → Fin N} (hq : Function.Injective q) (v : BitVec k) (y : BitVec N) :
    pick q (setBits q v y) = v := by
  ext j hj
  have h : ∃ j', q j' = q ⟨j, hj⟩ := ⟨⟨j, hj⟩, rfl⟩
  have hf : Fin.find (fun j' => q j' = q ⟨j, hj⟩) h = ⟨j, hj⟩ := hq (Fin.find_spec h)
  rw [getElem_pick q _ ⟨j, hj⟩, getElem_setBits, dite_eq_left h]
  simp only [hf]

public theorem agreeOff_setBits (q : Fin k → Fin N) (v : BitVec k) (y : BitVec N) : AgreeOff q y (setBits q v y) := by
  intro i hi
  have h : ¬∃ j, q j = i := fun ⟨j, hj⟩ => hi j hj
  rw [Fin.getElem_fin, Fin.getElem_fin, getElem_setBits, dite_eq_right h]

public theorem setBits_pick {q : Fin k → Fin N} {x y : BitVec N} (h : AgreeOff q x y) :
    setBits q (pick q y) x = y := by
  ext p hp
  rw [getElem_setBits q _ _ ⟨p, hp⟩]
  split
  · rename_i h'; rw [getElem_pick]; simp only [Fin.find_spec h']
  · rename_i h'; exact h ⟨p, hp⟩ fun j hj => h' ⟨j, hj⟩

public theorem getElem_setBits_off {k : ℕ} (q : Fin k → Fin N) (v : BitVec k) (y : BitVec N) {i : ℕ} (hi : i < N)
    (h : ∀ j, (q j : ℕ) ≠ i) : (setBits q v y)[i] = y[i] :=
  (agreeOff_setBits q v y ⟨i, hi⟩ fun j hj => h j (by rw [hj])).symm

public theorem getLsbD_setBits_off (q : Fin k → Fin N) (v : BitVec k) (y : BitVec N) {i : ℕ} (h : ∀ j, (q j : ℕ) ≠ i) :
    (setBits q v y).getLsbD i = y.getLsbD i := by
  obtain hi | hi := Nat.lt_or_ge i N
  · rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem hi, getElem_setBits_off q v y hi h]
  · rw [BitVec.getLsbD_of_ge _ _ hi, BitVec.getLsbD_of_ge _ _ hi]

/-- A word is another with bits set iff they agree off the wires and the set bits read back. -/
public theorem eq_setBits_iff {q : Fin k → Fin N} (hq : Function.Injective q) (x y : BitVec N) (v : BitVec k) :
    y = setBits q v x ↔ AgreeOff q x y ∧ v = pick q y := by
  constructor
  · rintro rfl; exact ⟨agreeOff_setBits q v x, (pick_setBits hq v x).symm⟩
  · rintro ⟨h, rfl⟩; exact (setBits_pick h).symm

public theorem getElem_setBits_at {q : Fin k → Fin N} (hq : Function.Injective q) (v : BitVec k) (y : BitVec N)
    (j : Fin k) {i : ℕ} {hi : i < N} (h : (q j : ℕ) = i) : (setBits q v y)[i] = v[(j : ℕ)] := by
  subst h; rw [← getElem_pick q (setBits q v y) j, pick_setBits hq]

/-- Setting the same wires twice is setting them once, to the later bits. -/
public theorem setBits_setBits (q : Fin k → Fin N) (u v : BitVec k) (y : BitVec N) :
    setBits q u (setBits q v y) = setBits q u y := by
  ext p hp
  rw [getElem_setBits q u (setBits q v y) ⟨p, hp⟩, getElem_setBits q u y ⟨p, hp⟩]
  split
  · rfl
  · rename_i h; rw [getElem_setBits q v y ⟨p, hp⟩, dite_eq_right h]

/-! ## `spread` composes and is read back by `pick` -/

/-- A written word's bit off the positions is clear … -/
public theorem getElem_spread_off {n k : ℕ} (q : Fin k → Fin n) (r : BitVec k) (p : Fin n) (hp : ∀ j, q j ≠ p) :
    (spread q r)[(p : ℕ)] = false := by
  simp [spread, BitVec.getElem_ofFnLE, hp]

/-- … and at an injective position it is the written bit. -/
public theorem getElem_spread_of {n k : ℕ} {q : Fin k → Fin n} (hq : Function.Injective q) (r : BitVec k) (j : Fin k) :
    (spread q r)[(q j : ℕ)] = r[(j : ℕ)] := by
  simp [spread, BitVec.getElem_ofFnLE, hq.eq_iff]

/-- XOR onto wires `qy` is not seen on wires `qx` disjoint from them. -/
public theorem pick_xor_spread {n a b : ℕ} {qx : Fin a → Fin n} {qy : Fin b → Fin n} (hd : ∀ i j, qx i ≠ qy j)
    (v : BitVec n) (r : BitVec b) : pick qx (v ^^^ spread qy r) = pick qx v := by
  ext j hj; simp [getElem_pick', getElem_spread_off qy r _ fun j' e => hd _ j' e.symm]

/-- Reading (writing) at positions `q ∘ e`: read `q` then `e` (spread by `e`, then by `q`). -/
public theorem pick_comp {k l W : ℕ} (q : Fin k → Fin W) (e : Fin l → Fin k) (u : BitVec W) :
    pick (q ∘ e) u = pick e (pick q u) := by
  ext j hj; simp [pick, BitVec.getElem_ofFnLE]

@[inherit_doc pick_comp]
public theorem spread_comp {k l W : ℕ} (q : Fin k → Fin W) (e : Fin l → Fin k) (v : BitVec l) :
    spread (q ∘ e) v = spread q (spread e v) := by
  ext p hp
  simp only [spread, BitVec.getElem_ofFnLE, Function.comp_apply, Fin.getElem_fin, decide_eq_true_eq,
    decide_eq_decide]
  exact ⟨fun ⟨j, hj, hv⟩ => ⟨e j, hj, j, rfl, hv⟩, fun ⟨i, hi, j, hji, hv⟩ => ⟨j, hji ▸ hi, hv⟩⟩

/-- Picking a row off a word XORed on that very row (injective) reads the XOR. -/
public theorem pick_xor_spread_self {k W : ℕ} {q : Fin k → Fin W} (hq : Function.Injective q) (u : BitVec W)
    (r : BitVec k) : pick q (u ^^^ spread q r) = pick q u ^^^ r := by
  ext j hj
  rw [BitVec.getElem_xor, getElem_pick _ _ ⟨j, hj⟩, getElem_pick _ _ ⟨j, hj⟩, BitVec.getElem_xor,
    getElem_spread_of hq r ⟨j, hj⟩]

/-- Agreeing off wires `f ∘ q`: agreeing off `f`, and on the wires `f` agreeing off `q`. -/
public theorem agreeOff_comp {k m n : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f) (q : Fin k → Fin m)
    (x y : BitVec n) : AgreeOff (f ∘ q) x y ↔ AgreeOff f x y ∧ AgreeOff q (pick f x) (pick f y) := by
  refine ⟨fun h => ⟨fun i hi => h i fun j => hi (q j), fun j hj => ?_⟩, fun ⟨h₁, h₂⟩ i hi => ?_⟩
  · simp only [Fin.getElem_fin, getElem_pick]
    exact h (f j) fun j' e => hj j' (hf e)
  · by_cases hi' : ∃ j, f j = i
    · obtain ⟨j, rfl⟩ := hi'
      have e := h₂ j fun j' e => hi j' (congrArg f e)
      simp only [Fin.getElem_fin, getElem_pick] at e
      exact e
    · exact h₁ i fun j e => hi' ⟨j, e⟩

/-! ## One bit -/

variable {n : ℕ}

/-- Flip bit `i` if `c`. -/
@[expose] public def flipIf (c : Bool) (i : Fin n) (u : BitVec n) : BitVec n := if c then u ^^^ BitVec.twoPow n i else u

public theorem getElem_flipIf (c : Bool) (i : Fin n) (u : BitVec n) (j : ℕ) (hj : j < n) :
    (flipIf c i u)[j] = (u[j] ^^ (c && decide (j = i))) := by
  cases c <;> simp [flipIf]

public theorem getElem_flipIf_ne (c : Bool) {i : Fin n} (u : BitVec n) {j : Fin n} (h : j ≠ i) :
    (flipIf c i u)[(j : ℕ)] = u[(j : ℕ)] := by
  simp [getElem_flipIf, Fin.val_ne_of_ne h]

public theorem getLsbD_flipIf (c : Bool) (i : Fin n) (u : BitVec n) (j : ℕ) :
    (flipIf c i u).getLsbD j = if j = i then u.getLsbD j ^^ c else u.getLsbD j := by
  by_cases hj : j < n
  · split <;> simp [getElem_flipIf, *]
  · simp [show j ≠ i by omega, not_lt.1 hj]

@[simp] public theorem flipIf_false (i : Fin n) (u : BitVec n) : flipIf false i u = u := rfl

public theorem flipIf_flipIf' (c d : Bool) (i : Fin n) (u : BitVec n) :
    flipIf c i (flipIf d i u) = flipIf (d ^^ c) i u := by
  ext; cases c <;> cases d <;> simp [getElem_flipIf]

public theorem flipIf_flipIf (c : Bool) (i : Fin n) (u : BitVec n) : flipIf c i (flipIf c i u) = u := by
  rw [flipIf_flipIf', Bool.xor_self, flipIf_false]

end Crypto
