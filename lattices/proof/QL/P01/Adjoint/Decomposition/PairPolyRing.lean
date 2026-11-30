/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Adjoint.Chains.Chain
public import QL.P01.Pair.Poly
import QL.P01.Adjoint.Chains.Ring

/-! # Rings of matrices and chains in polynomial time -/

public section

namespace QL

open Matrix Submodule
open scoped Pointwise

variable {Γ : Ctx}

namespace Pair

section
variable {M : Γ.ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, ZGen (M i)] [∀ i, LawfulZGen (M i)] [∀ i, Enc (M i)] [PZ M]
  {A B : ∀ i, Submodule ℤ (M i)}

@[poly 1100] theorem poly_zsmul {c : Γ.ι → ℤ} (hc : Poly Γ c) (hA : Poly Γ A) (h : ∀ i, (A i).FG) :
    Poly Γ fun i => c i • A i := Poly.zsmul hA (hc.weaken.z_smul .var) h

variable (h0 : Poly Γ fun i => (0 : M i))
include h0

/-- `poly_zsmul` with the dimension given apart. -/
theorem poly_zsmul' {c : Γ.ι → ℤ} (hc : Poly Γ c) (hA : Poly Γ A) (h : ∀ i, (A i).FG) :
    Poly Γ fun i => c i • A i := Poly.zsmul hA (hc.weaken.z_smul .var) h

@[poly] theorem un_dimTwo (hA : Poly Γ A) (hB : Poly Γ B) (h : ∀ i, (A i).FG) (h' : ∀ i, (B i).FG) :
    PolyU Γ fun i => dimTwo (A i) (B i) := (Poly.const 2).un_log (Poly.zrelIndex hB hA h' h)

@[poly] theorem poly_dimTwo (hA : Poly Γ A) (hB : Poly Γ B) (h : ∀ i, (A i).FG) (h' : ∀ i, (B i).FG) :
    Poly Γ fun i => dimTwo (A i) (B i) := by poly

end

variable {ι ι' : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)]
  [∀ i, Enc.Injective (ι i)] [∀ i, Fintype (ι' i)] [∀ i, Enumeration (ι' i)] [∀ i, Enc (ι' i)]
  {S X : ∀ i, Matrix (ι i) (ι i) ℚ} {L N : ∀ i, Submodule ℤ (ι i → ℚ)}
  {g : ∀ i, Matrix (ι' i) (ι i) ℚ} {Ω : ∀ i, List (List (Matrix (ι i) (ι i) ℚ))}
  {Ω' : ∀ i, List (List (Matrix (ι' i) (ι' i) ℚ))} {r q q' : ∀ i, Submodule ℤ (Matrix (ι i) (ι i) ℚ)} {n : Γ.ι → ℕ}

/-- The number `k` of Theorem 31.2; it is at most the rank. -/
theorem un_kOf (hι : PolyEnum Γ ι) (hL : Poly Γ L) (hN : Poly Γ N) (h : ∀ i, IsPair (S i) (N i) (L i)) :
    PolyU Γ fun i => kOf (L i) (N i) := by
  have h0 := Poly.pi_zero hι (.const (0 : ℚ))
  have fg i : ((2 : ℤ) • L i).FG := (h i).latL.fg.map _
  have le i : N i ⊔ (2 : ℤ) • L i ≤ L i := sup_le (h i).le (smul_le_self_of_tower ..)
  have small := small_near hι hL (h · |>.latL) (.const 1)
  have double := (poly_zsmul' h0 (.const 2) hL (h · |>.latL.fg)).resize_small small
    fun _ => .of_two_le le_rfl (smul_le_self_of_tower ..)
  have sum := (Poly.zsup hN double (h · |>.latN.fg) fg).resize_small small fun i => .of_two_le le_sup_right (le i)
  exact (Poly.un_const 1).un_max (Poly.resize_small (un_dimTwo h0 sum double (fun i => (h i).latN.fg.sup (fg i)) fg)
    (.un hι.card_bd) fun i => (h i).dimTwo_le_card)

/-! ## Products -/

@[poly] theorem poly_mul (h0 : Poly Γ fun i => (0 : Matrix (ι i) (ι i) ℚ)) (hq : Poly Γ q) (hq' : Poly Γ q')
    (h : ∀ i, (q i).FG) (h' : ∀ i, (q' i).FG) : Poly Γ fun i => q i * q' i := by
  have hι := h0.enum_of_matrix
  have products : Poly Γ fun i =>
      ((List.ofFn (zgen (q i))).product (List.ofFn (zgen (q' i)))).map fun p => p.1 * p.2 :=
    (hq.zgen_list.list_product hq'.zgen_list).list_map
      ((Poly.const 1).matrix_mul hι.weaken Poly.var.fst Poly.var.snd)
  refine (h0.zspan_list products).congr fun i => ?_
  conv_rhs => rw [← span_ofFn_zgen (h i), ← span_ofFn_zgen (h' i), span_mul_span]
  exact congrArg _ (Set.ext fun _ => by simp [Set.mem_mul, and_assoc, -List.mem_ofFn])

/-! ## Tests -/

omit [∀ i, DecidableEq (ι i)] in
@[poly] theorem poly_respects (hι : PolyEnum Γ ι) (hg : Poly Γ g) (hΩ : Poly Γ Ω) (hΩ' : Poly Γ Ω') :
    Poly Γ fun i => Respects (g i) (endStr (Ω i)) (endStr (Ω' i)) := by
  have test (i) : Respects (g i) (endStr (Ω i)) (endStr (Ω' i)) ↔ (Ω i).length = (Ω' i).length ∧ ∀ p ∈ (Ω i).zip (Ω' i),
      p.1.map (g i * ·) ⊆ p.2.map (· * g i) ∧ p.2.map (· * g i) ⊆ p.1.map (g i * ·) := by
    rw [Respects, endStr, endStr, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_iff_zip,
      Prod.forall]
    refine and_congr_right fun _ => forall₃_congr fun a b _ => Set.Subset.antisymm_iff.trans ?_
    simp [Set.subset_def, List.subset_def]
  simp only [test]
  poly

/-! ## Powers modulo `2𝔯` -/

variable (h0 : Poly Γ fun i => (0 : Matrix (ι i) (ι i) ℚ)) (hr : Poly Γ r)
  (small : Small Γ (fun i => Submodule ℤ (Matrix (ι i) (ι i) ℚ)) fun i X => (2 : ℤ) • r i ≤ X ∧ X ≤ r i)
include h0

include hr small in
theorem poly_two_smul (h : ∀ i, (r i).FG) : Poly Γ fun i => (2 : ℤ) • r i :=
  (Poly.zsmul hr ((Poly.const 2).z_smul .var) h).resize_small small fun _ => ⟨le_rfl, smul_le_self_of_tower ..⟩

section
variable (two : Poly Γ fun i => (2 : ℤ) • r i)
include two

/-- `𝔞 𝔟 + 2𝔯`, in a context that extends the one in which `2𝔯` is computed. -/
theorem poly_mul_sup {α : Γ.ι → Type} [∀ i, Enc (α i)] {P : ∀ i, α i → Prop}
    {a b : ∀ p : (Γ.ext α P).ι, Submodule ℤ (Matrix (ι p.1) (ι p.1) ℚ)} (h : ∀ i, (r i).FG)
    (ha : Poly _ a) (hb : Poly _ b) (fga : ∀ p, (a p).FG) (fgb : ∀ p, (b p).FG) :
    Poly (Γ.ext α P) fun p => a p * b p ⊔ (2 : ℤ) • r p.1 :=
  Poly.zsup (poly_mul h0.weaken ha hb fga fgb) two.weaken (fun p => (fga p).mul (fgb p)) fun _ => (h _).map _

end

include hr small in
/-- The index of nilpotency, from a bound for it: the groups `𝔮^f + 2𝔯` are formed in turn, each from the one before,
until `2𝔯` is reached. -/
theorem un_nilIndex (hq : Poly Γ q) (hn : PBd Γ n) (h : ∀ i, (r i).FG)
    (hm : ∀ i, r i * r i ≤ r i) (nil : ∀ i, IsNil (r i) (q i) (n i)) : PolyU Γ fun i => nilIndex (r i) (q i) := by
  classical
  have two := poly_two_smul h0 hr small h
  have least i := (nil i).nilIndex
  have last i : nilIndex (r i) (q i) - 1 + 1 = nilIndex (r i) (q i) := Nat.sub_add_cancel (least i).1.one_le
  have fg_two (i) : ((2 : ℤ) • r i).FG := (h i).map _
  let round i (s : UnaryNumber × Submodule ℤ (Matrix (ι i) (ι i) ℚ)) :
      (UnaryNumber × Submodule ℤ (Matrix (ι i) (ι i) ℚ)) ⊕ UnaryNumber :=
    if s.2 = (2 : ℤ) • r i then .inr s.1 else .inl (⟨s.1.n + 1⟩, s.2 * q i ⊔ (2 : ℤ) • r i)
  refine Poly.loop (I := fun i s => s.1.n ≤ n i ∧ (2 : ℤ) • r i ≤ s.2 ∧ s.2 ≤ r i) round
    (fun i j => (⟨j + 1⟩, q i ^ (j + 1) ⊔ (2 : ℤ) • r i)) (n := fun i => nilIndex (r i) (q i) - 1)
    (hn.of_le fun i => (Nat.sub_le ..).trans (least i).2) ?start (fun i j hj => ⟨?count, le_sup_right, ?inside⟩)
    ((Small.un hn).prod small) (fun i j hj => ?next) (fun i => ?stop) ?time
  case start => exact ((Poly.const _).mk hq).congr fun i => by rw [pow_one, sup_eq_left.2 (nil i).two_le]
  case count => exact (Nat.succ_le_succ hj).trans ((last i).trans_le (least i).2)
  case inside =>
    exact sup_le ((pow_le_pow_left' (nil i).le _).trans (Adjoint.pow_succ_le (hm i) j)) (smul_le_self_of_tower ..)
  case next =>
    have early : ¬q i ^ (j + 1) ⊔ (2 : ℤ) • r i = (2 : ℤ) • r i := fun e =>
      (Nat.sInf_le (s := {f | 1 ≤ f ∧ q i ^ f ≤ (2 : ℤ) • r i}) ⟨j.succ_pos, sup_eq_right.1 e⟩).not_gt
        (Nat.add_lt_of_lt_sub hj)
    simp only [round, ite_eq_right early]
    rw [Submodule.sup_mul, ← pow_succ, sup_assoc,
      sup_eq_right.2 (le_sup_right.trans (Adjoint.mul_smul_le (hm i) (nil i).le 2))]
  case stop => simp only [round, last, ite_eq_left (sup_eq_right.2 (least i).1.pow_le)]
  case time =>
    refine (Poly.var.snd.zeq two.weaken (fun p => (h _).of_le p.2.2.2.2) fun _ => fg_two _).ite' Poly.var.fst.inr
      (Poly.var.fst.un_succ.mk (poly_mul_sup h0 two h Poly.var.snd hq.weaken (fun p => (h _).of_le p.2.2.2.2)
        fun _ => (h _).of_le (nil _).le)).inl

end Pair

end QL
