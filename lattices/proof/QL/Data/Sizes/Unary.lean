/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Data.Number.Fin
public import QL.Poly.Tactic.Rules
public import QL.Poly.Given.Tuple

/-! # Polynomial bounds are computed in unary -/

public section

namespace QL

open QL.BinaryTree

theorem PBd.monomial {Γ : Ctx} {m : Γ.ι → ℕ} (h : PBd Γ m) (k d : ℕ) : PBd Γ fun i => 2 ^ k * (m i + 1) ^ d :=
  (((two_pow k).succ_mul (h.succ_pow d)).add (const 1)).of_le fun i => by
    rw [Nat.sub_add_cancel Nat.one_le_two_pow, Nat.sub_add_cancel (Nat.one_le_pow _ _ (m i).succ_pos)]
    exact (Nat.sub_add_cancel (Nat.mul_pos k.two_pow_pos (Nat.pow_pos (m i).succ_pos))).ge

theorem PolyU.monomial {Γ : Ctx} {m : Γ.ι → ℕ} (hm : PolyU Γ m) (k d : ℕ) (hb : PBd Γ m := hm.bd) :
    PolyU Γ fun i => 2 ^ k * (m i + 1) ^ d :=
  have base : Poly Γ m := hm.toPoly.resize
    ((((PBd.const 2).mul hb.lg).add (.const 1)).of_le fun i => leafCount_nat_le_of_lt (m i).lt_size_self)
  .of_bd (((Poly.const 2).nat_pow (.un_const k)).nat_mul (base.nat_succ.nat_pow (.un_const d))) (hb.monomial k d)

/-- A polynomial bound in a size below `m` is computed from `m`. -/
theorem PBd.exists_un {Γ Δ : Ctx} {t : Δ.ι → ℕ} (h : PBd Δ t) {φ : Δ.ι → Γ.ι} {m : Γ.ι → ℕ} (hm : PolyU Γ m)
    (le : ∀ k, Δ.sz k ≤ m (φ k)) (hb : PBd Γ m := hm.bd) : ∃ f, PolyU Γ f ∧ ∀ k, t k ≤ f (φ k) :=
  have ⟨d, h⟩ := h.exists_lt
  ⟨_, hm.monomial d.1 d.2 hb,
    fun k => (h k).le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (le k)) _))⟩

/-- A polynomial bound is computed in unary if the size is. -/
theorem PBd.exists_polyU {Γ : Ctx} {n : Γ.ι → ℕ} (h : PBd Γ n) (hs : PolyU Γ Γ.sz) : ∃ m, PolyU Γ m ∧ ∀ i, n i ≤ m i :=
  have short : PolyU Γ Γ.sz :=
    hs.resize ((sz.succ_mul (two_pow 1)).of_le fun i => (size_ofUnary (Γ.sz i)).trans_le (by omega))
  h.exists_un (φ := fun i => i) short (fun _ => le_rfl) sz

/-- Polynomial bounds are computed in unary. -/
@[expose] def Ctx.Unary (Γ : Ctx) : Prop := ∀ n, PBd Γ n → ∃ m, PolyU Γ m ∧ ∀ i, n i ≤ m i

/-- A bound that does not read the last object is computed in `Γ`; any other from its two parts. -/
theorem Ctx.Unary.ext {Γ : Ctx} (h : Γ.Unary) (α : Γ.ι → Type) [∀ i, Enc (α i)] (P : ∀ i, α i → Prop) :
    (Γ.ext α P).Unary := fun _ hn =>
  have ⟨c, _, _, hm, hm', le⟩ := hn.split
  match (if unread : c = 0 then .inl unread else .inr unread : (c = 0) ⊕' (c ≠ 0)) with
  | .inl unread =>
    have ⟨_, whole, e⟩ := h _ (hm.add (hm'.add (.const 1)))
    ⟨_, whole.weaken, fun p => (le p).trans (by simpa [unread] using e p.1)⟩
  | .inr _ =>
    have ⟨_, hm, e⟩ := h _ hm; have ⟨_, hm', e'⟩ := h _ hm'
    have hx : PolyU (Γ.ext α P) fun p => leafCount p.2.1 + 1 :=
      Poly.var.un_leafCount.un_succ.resize ((PBd.var.add (.const 2)).of_le fun _ => (size_ofUnary _).le)
    ⟨_, (hm.weaken.un_add ((hx.un_pow c).un_mul hm'.un_succ.weaken)).resize ((hm.bd.weaken.add
        (((PBd.var.succ_pow c).succ_mul hm'.bd.weaken).add (.const 2))).of_le fun p => by
        rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (Nat.succ_pos _))]
        exact (size_ofUnary _).trans_le (by dsimp only [Nat.succ_eq_add_one]; omega)),
      fun p => (le p).trans (Nat.add_le_add (e _) (Nat.mul_le_mul_left _ (Nat.succ_le_succ (e' _))))⟩

theorem Ctx.Unary.of_sz {Γ : Ctx} (h : PolyU Γ Γ.sz) : Γ.Unary := fun _ hn => hn.exists_polyU h

theorem Ctx.Unary.sub {Γ : Ctx} (h : Γ.Unary) (R : Γ.ι → Prop) : (Γ.sub R).Unary := fun _ hn =>
  have ⟨_, hm, le⟩ := h _ hn.of_sub
  ⟨_, hm.weakenSub, fun p => le_trans (by simp [p.2]) (le p.1)⟩

theorem Ctx.Unary.cons {Γ : Ctx} {α : Type} [Enc α] (h : Γ.Unary) : (Γ.cons α).Unary := fun _ hn =>
  have ⟨_, hm, le⟩ := h.ext (fun _ => α) (fun _ _ => True) _ (hn.le ext_le_cons)
  ⟨_, hm.le cons_le_ext, fun p => le ⟨p.2, p.1, trivial⟩⟩

end QL
