/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Long.Closings.Opens
import Batteries.Data.BitVec.Lemmas

/-! # An object that the first run and the main run both read is computed once, before them -/

public section

namespace QL.Long

open Machine
open Crypto (Word)
open scoped Function

private theorem prefix_drop_behind {k R : ℕ} {l : List Bool} (short : l.length ≤ 64 * R) (input : List Word) :
    l <+: (inputBits (k + R) (behind k R input (BinaryTree.bits l))).drop (64 * k) := by
  rw [behind, inputBits_append (by simp), List.drop_left' (by simp), List.prefix_iff_getElem?]
  intro i hi
  have inside : i / 64 < R := by omega
  have place : 64 * (i / 64) + i % 64 = i := Nat.div_add_mod ..
  rw [getElem?_inputBits, ite_eq_left (hi.trans_le short)]
  simp [outWords, outBits, inside, hi, hi.trans_le short, place, Nat.mod_lt,
    BitVec.getLsbD_ofFnLE, -BitVec.getLsbD_eq_getElem]

/-- One short run writes `w i` behind the input; the runs at the level `k'` read it there. -/
theorem exists_front {ι : Type} {lv x} {ps : ι → List ℕ} {input : ι → List Word} {k : ι → ℕ} {w : ι → BinaryTree}
    (told : ∀ i, Spans lv x (ps i) (input i) (k i)) (hw : Poly (top k input) w) :
    ∃ᵈ (lv' : Par) (f : Front), ∃ k' work, PBd (top k input) k' ∧ (∀ i, k i ≤ k' i) ∧ Poly (top k' work) w ∧
      ∀ i, Spans lv' x (ps i) (work i) (k' i) ∧ Handed (some f) x (ps i) (input i) (work i) (k' i) := by
  obtain ⟨c, s, hs, run⟩ := hw.val_prefixCode.1
  obtain ⟨a, rounds⟩ := ((hs.max (.length hw.val_prefixCode)).max (.const 2)).exists_roundsAt
  simp only [max_le_iff] at rounds
  let f : Front := ⟨lv, c, a⟩
  choose j power above below using fun i => f.exists_pow (told i).eval
  have result i : f.rounds.eval (Par.params (ps i)) = 2 ^ j i + k i := congrArg₂ (· + ·) (power i) (told i).eval
  have wide i : 2 * k i < 2 ^ j i ∧ (w i).prefixCode.length ≤ 2 ^ j i := by
    have : (w i).prefixCode.length ≤ roundsAt a (k i) ∧ 2 ≤ roundsAt a (k i) := ⟨(rounds i).1.2, (rounds i).2⟩
    constructor <;> nlinarith [above i]
  obtain ⟨k', sum⟩ : ∃ k' : ι → ℕ, ∀ i, k' i = k i + (2 ^ j i + k i) := ⟨_, fun _ => rfl⟩
  let work i := behind (k i) (2 ^ j i + k i) (input i) (BinaryTree.bits (w i).prefixCode)
  have level : Poly (top k' work) k' := top_level.toPoly
  have base : Poly (top k' work) k := by
    refine (by poly : Poly (top k' work) fun i => (k' i - 2 ^ (k' i).log2) / 2).congr fun i => ?_
    have := (wide i).1
    have := sum i
    rw [show (k' i).log2 = j i from (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by omega⟩]
    omega
  have read : Poly (top k' work) w := (Poly.list_drop ((Poly.const 64).nat_mul base) top_bits).of_prefix fun i =>
    sum i ▸ prefix_drop_behind ((wide i).2.trans (by omega)) _
  refine ⟨lv.add f.rounds, f, k', work, ?_, fun i => sum i ▸ Nat.le_add_right .., read, fun i => ⟨?_, k i, _, told i,
    (run i).mono (rounds i).1.1, by rw [result, sum], result i ▸ congrArg (behind _ _ _) (enc_bits _).symm⟩⟩
  · have rounds := (PBd.sz (Γ := top k input)).roundsAt a
    have power := ((PBd.const 2).mul ((rounds.mul (PBd.sz.add (.const 2))).add (.const _))).of_le below
    exact (PBd.sz.add (power.add .sz)).of_le fun i => (sum i).le
  · have := sum i
    have := (j i).two_pow_pos
    have parts := (told i).below.mono (show k i + x ≤ k' i + x by omega)
    refine ⟨(told i).four, (congrArg₂ (· + ·) (told i).eval (result i)).trans (sum i).symm,
      ⟨parts, Par.Below.wide parts ((result i).trans_le (by omega)), ?_⟩, by simp [work, behind, sum],
      fun p hp => ((told i).small p hp).trans (by omega)⟩
    exact (congrArg₂ (· + ·) (told i).eval (result i)).trans_le (by omega)

variable {Γ : Ctx} {ps : Γ.ι → List ℕ} {input : Γ.ι → List Word} {v : Γ.ι → BinaryTree}

/-- The program computes `v i` first; from then on it holds `v i` beside the input. -/
theorem Opens.holding (o : Opens Γ ps input) (hv : PolyT Γ v) :
    Opens (Γ.holding v) ps input ∧ Found (Γ.holding v) ps input := by
  obtain ⟨lv, x, k, hk, up, first, spans⟩ := o.found
  have both : Poly Γ fun i => Γ.inp i ⫶ v i := PolyT.cons ⟨.inp, o.short⟩ hv
  have binary : (Γ.holding v).Binary (Eq on ps) := fun n hn =>
    (o.binary n hn).imp fun _ hm => ⟨hm.1.le .holding, hm.2⟩
  obtain ⟨lv', f, k', work, hk', le, read, start⟩ := exists_front spans (both.le up)
  have higher : (top k' work).Le ((top k input).on fun _ => .nil) id :=
    .of_sz (Poly.const BinaryTree.nil).1 (PBd.sz.of_le le)
  have sizes : ((top k input).on fun _ => .nil).Le (Γ.on fun _ => .nil) id := ⟨.inp, up.bounds⟩
  have level : PBd (Γ.allow k) k' := PBd.via (Γ := Γ.allow k) hk' id (.allowed Γ k)
  have allowed : (Γ.allow k).Le Γ id := ⟨.inp, Ctx.Bounds.refl.older⟩
  exact ⟨⟨o.two, o.power, o.unary.le .holding, binary, both.2, lv, x, k, hk, up.trans (.on both.1), first, spans⟩,
    lv', x, some f, k', work, PBd.via (Γ := Γ) hk' id hk,
    ⟨read.1, (higher.trans sizes).bounds⟩,
    fun n hn => (first n (hn.along (allowed.allow k' level).bounds)).along higher.bounds, start⟩

end QL.Long
