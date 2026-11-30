/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import Batteries.Data.BitVec.Lemmas
public import Batteries.Data.BitVec.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.FinEnum
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Set.Card

/-! # Bit vectors of any width

Fields of appended and extended vectors; little-endian concatenation `glue` and the splitting equivalences. -/

namespace Crypto

/-- A bit indexed by `p : Fin W`, `u[(p : ℕ)]`, is in range by `p.isLt`; tried before `omega`. -/
scoped macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| exact Fin.isLt _)

/-! ## Fields of appended words; injectivity -/

/-- A field of the high part starting at its bottom. -/
public theorem extractLsb'_append_high {M L : ℕ} (hi : BitVec M) (lo : BitVec L) (l : ℕ) :
    (hi ++ lo).extractLsb' L l = hi.extractLsb' 0 l := by
  rw [BitVec.extractLsb'_append_eq_of_le (by omega), Nat.sub_self]

/-- Appending is injective in both parts at once. -/
public theorem append_inj {m n : ℕ} {a c : BitVec m} {b d : BitVec n} (h : a ++ b = c ++ d) : a = c ∧ b = d := by
  have h1 := congrArg (BitVec.extractLsb' n m) h
  have h2 := congrArg (BitVec.extractLsb' 0 n) h
  rw [BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_left] at h1
  rw [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_right] at h2
  exact ⟨h1, h2⟩

/-- A field wholly past the width is zero. -/
public theorem extractLsb'_of_le {m : ℕ} (v : BitVec m) {s : ℕ} (l : ℕ) (h : m ≤ s) : v.extractLsb' s l = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [BitVec.getLsbD_of_ge v _ (show m ≤ s + b by omega)]

/-! ## Little-endian concatenation -/

/-- `u` in the low bits and `v` above it: `v ++ u` with width `a + b`. -/
@[expose] public def glue {a b : ℕ} (u : BitVec a) (v : BitVec b) : BitVec (a + b) := (v ++ u).cast (Nat.add_comm b a)

public theorem getLsbD_glue {a b : ℕ} (u : BitVec a) (v : BitVec b) (i : ℕ) :
    (glue u v).getLsbD i = if i < a then u.getLsbD i else v.getLsbD (i - a) := by
  simp [glue, BitVec.getLsbD_append]

public theorem extractLsb'_glue_low {a b : ℕ} (u : BitVec a) (v : BitVec b) : (glue u v).extractLsb' 0 a = u := by
  rw [glue, BitVec.extractLsb'_cast, BitVec.extractLsb'_append_eq_right]

public theorem extractLsb'_glue_high {a b : ℕ} (u : BitVec a) (v : BitVec b) : (glue u v).extractLsb' a b = v := by
  rw [glue, BitVec.extractLsb'_cast, BitVec.extractLsb'_append_eq_left]

public theorem glue_extractLsb' {a b : ℕ} (z : BitVec (a + b)) : glue (z.extractLsb' 0 a) (z.extractLsb' a b) = z := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [getLsbD_glue]; grind

/-- Gluing a zero tag above `u` zero-extends it. -/
public theorem glue_zero {a b : ℕ} (u : BitVec a) : glue u (0 : BitVec b) = u.setWidth (a + b) := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  simp only [getLsbD_glue, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  split
  · rfl
  · rw [BitVec.getLsbD_of_ge u i (Nat.le_of_not_lt ‹_›)]; simp

public theorem glue_assoc {a b c : ℕ} (x : BitVec a) (y : BitVec b) (z : BitVec c) :
    glue (glue x y) z = (glue x (glue y z)).cast (Nat.add_assoc a b c).symm :=
  BitVec.eq_of_getLsbD_eq fun i _ => by simp only [getLsbD_glue, BitVec.getLsbD_cast]; grind

/-- A vector of `a + b` bits is a pair of a low and a high part. -/
@[expose] public def splitEquiv (a b : ℕ) : BitVec a × BitVec b ≃ BitVec (a + b) where
  toFun p := glue p.1 p.2
  invFun z := (z.extractLsb' 0 a, z.extractLsb' a b)
  left_inv p := by simp [extractLsb'_glue_low, extractLsb'_glue_high]
  right_inv z := glue_extractLsb' z

public theorem exists_glue {a b : ℕ} (z : BitVec (a + b)) : ∃ u v, z = glue u v := ⟨_, _, (glue_extractLsb' z).symm⟩

public theorem sum_split {a b : ℕ} {M : Type} [AddCommMonoid M] (F : BitVec (a + b) → M) :
    ∑ z, F z = ∑ u : BitVec a, ∑ v : BitVec b, F (glue u v) := by
  rw [← Fintype.sum_prod_type', ← (splitEquiv a b).sum_comp]; rfl

/-- Words of equal widths. -/
@[expose] public def castEquiv {n m : ℕ} (h : n = m) : BitVec n ≃ BitVec m where
  toFun := BitVec.cast h
  invFun := BitVec.cast h.symm
  left_inv x := by simp
  right_inv x := by simp

/-- Appending, high part above low, as an equivalence onto words of width `k = n + m`. -/
@[expose] public def appendEquiv (m n : ℕ) {k : ℕ} (h : n + m = k) : BitVec m × BitVec n ≃ BitVec k :=
  ((Equiv.prodComm _ _).trans (splitEquiv n m)).trans (castEquiv h)

public theorem appendEquiv_apply {m n k : ℕ} (h : n + m = k) (p : BitVec m × BitVec n) :
    appendEquiv m n h p = (p.1 ++ p.2).cast ((Nat.add_comm m n).trans h) := by
  obtain ⟨x, y⟩ := p
  simp only [appendEquiv, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, splitEquiv, Equiv.coe_fn_mk,
    glue, castEquiv, BitVec.cast_cast]

/-- Appending is a bijection from pairs of words to words (`appendEquiv` with no cast). -/
public theorem BitVec.append_bijective (m n : ℕ) : Function.Bijective fun p : BitVec m × BitVec n => p.1 ++ p.2 := by
  have e : (fun p : BitVec m × BitVec n => p.1 ++ p.2) = appendEquiv m n (Nat.add_comm n m) := by
    funext p; rw [appendEquiv_apply, BitVec.cast_eq]
  rw [e]; exact (appendEquiv m n _).bijective

/-! ## Bits of a concatenation -/

public theorem getElem_glue_lo {a b : ℕ} (u : BitVec a) (v : BitVec b) (i : Fin a) :
    (glue u v)[(i : ℕ)]'(by have := i.isLt; omega) = u[(i : ℕ)] := by
  rw [← BitVec.getLsbD_eq_getElem, getLsbD_glue]; simp [BitVec.getLsbD_eq_getElem]

public theorem getElem_glue_hi {a b : ℕ} (u : BitVec a) (v : BitVec b) (i : Fin b) :
    (glue u v)[a + (i : ℕ)]'(by have := i.isLt; omega) = v[(i : ℕ)] := by
  rw [← BitVec.getLsbD_eq_getElem, getLsbD_glue]; simp [BitVec.getLsbD_eq_getElem]

public theorem glue_inj {a b : ℕ} {u u' : BitVec a} {v v' : BitVec b} : glue u v = glue u' v' ↔ u = u' ∧ v = v' :=
  (splitEquiv a b).injective.eq_iff (a := (u, v)) (b := (u', v')) |>.trans Prod.mk_inj

/-! ## A bit vector as its tuple of bits -/

/-- `n` bits as a bit string. -/
@[expose] public def toBV {n : ℕ} (x : Fin n → Bool) : BitVec n := .ofFnLE x

/-- The `n` lowest bits of a bit string. -/
@[expose] public def ofBV {m : ℕ} (n : ℕ) (x : BitVec m) : Fin n → Bool := fun j => x.getLsbD j

@[simp] public theorem getLsbD_toBV {n : ℕ} (x : Fin n → Bool) (j : ℕ) :
    (toBV x).getLsbD j = if h : j < n then x ⟨j, h⟩ else false := BitVec.getLsbD_ofFnLE ..

@[simp] public theorem getElem_toBV {n : ℕ} (x : Fin n → Bool) {j : ℕ} (h : j < n) : (toBV x)[j] = x ⟨j, h⟩ :=
  BitVec.getElem_ofFnLE ..

@[simp] public theorem ofBV_apply {m n : ℕ} (x : BitVec m) (j : Fin n) : ofBV n x j = x.getLsbD j := rfl

@[simp] public theorem ofBV_toBV {n : ℕ} (x : Fin n → Bool) : ofBV n (toBV x) = x := by funext j; simp

@[simp] public theorem toBV_ofBV {n : ℕ} (x : BitVec n) : toBV (ofBV n x) = x := by ext j h; simp [h]

/-- A word is the tuple of its bits. -/
@[expose] public def bitsEquiv (w : ℕ) : BitVec w ≃ (Fin w → Bool) where
  toFun x i := x[(i : ℕ)]
  invFun := toBV
  left_inv x := by ext i hi; simp
  right_inv f := by ext i; simp

@[simp] public theorem bitsEquiv_apply {w : ℕ} (x : BitVec w) (i : Fin w) : bitsEquiv w x i = x[(i : ℕ)] := rfl

end Crypto
