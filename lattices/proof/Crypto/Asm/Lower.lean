/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.Assemble
import Crypto.Words.WriteAt

/-! # Operands and store instructions mean on the machine what they mean in the code, once the literals are loaded -/

namespace Crypto.Asm

open Prog (Store)

variable {p q : Pool} {D : Store}

/-- The literals of the pool are in their registers. -/
public structure Pool.Loaded (p : Pool) (D : Store) : Prop where
  data : ∀ v ∈ p.data, D.regs (2 * v + 1) = .ofNat _ v
  addr : ∀ v ∈ p.addr, D.aregs (2 * v + 5) = v

public instance : HasSubset Pool := ⟨fun p q => (∀ v ∈ p.data, v ∈ q.data) ∧ ∀ v ∈ p.addr, v ∈ q.addr⟩

public theorem Pool.subset_iff : p ⊆ q ↔ (∀ v ∈ p.data, v ∈ q.data) ∧ ∀ v ∈ p.addr, v ∈ q.addr := .rfl

@[simp] public theorem Pool.subset_refl (p : Pool) : p ⊆ p := ⟨fun _ => id, fun _ => id⟩

@[simp] public theorem Pool.empty_subset (p : Pool) : ∅ ⊆ p :=
  ⟨fun v h => (NatSet.notMem_empty v h).elim, fun v h => (NatSet.notMem_empty v h).elim⟩

@[simp] public theorem Pool.union_subset {r : Pool} : p ∪ q ⊆ r ↔ p ⊆ r ∧ q ⊆ r := by
  change (∀ v ∈ p.data ∪ q.data, _) ∧ (∀ v ∈ p.addr ∪ q.addr, _) ↔ _
  simp only [subset_iff, NatSet.mem_union, or_imp, forall_and]; tauto

public theorem Pool.subset_union_left : p ⊆ p ∪ q := (union_subset.1 (subset_refl _)).1

public theorem Pool.subset_union_right : q ⊆ p ∪ q := (union_subset.1 (subset_refl _)).2

public theorem Pool.subset_trans {r : Pool} (h : p ⊆ q) (h' : q ⊆ r) : p ⊆ r :=
  ⟨fun v hv => h'.1 v (h.1 v hv), fun v hv => h'.2 v (h.2 v hv)⟩

@[simp] public theorem Pool.fold_subset {ι : Type} (s : Finset ι) (f : ι → Pool) :
    s.fold (· ∪ · : Pool → Pool → Pool) ∅ f ⊆ p ↔ ∀ i ∈ s, f i ⊆ p := by
  induction s using Finset.cons_induction <;> simp [*]

@[simp] public theorem DOp.pool_lit_subset {w : Word} : DOp.pool (.lit w) ⊆ p ↔ w.toNat ∈ p.data := by
  simp [DOp.pool, Pool.subset_iff]

/-- The words that are loaded: the literals, and the pieces of the addresses that do not fit into a word. -/
public theorem Pool.mem_words_iff {v : ℕ} : v ∈ p.words ↔
    (v ∈ p.data ∨ v ∈ p.addr) ∨ ∃ u ∈ p.addr.toList, ¬u < maxWord ∧ (v = u % maxWord ∨ v = maxWord) := by
  unfold Pool.words
  induction p.addr.toList with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons]
    split <;> simp [*] <;> grind

/-- A pool whose words are among `D` and whose addresses, all short, are among `A`. -/
public theorem Pool.length_le_of_short {D A : List ℕ} (h : p ⊆ ⟨.ofList D, .ofList A⟩) (short : ∀ v ∈ A, v < maxWord) :
    p.length ≤ D.length + 2 * A.length := by
  simp only [subset_iff, NatSet.mem_ofList] at h
  have words : p.words.toList.length ≤ (D ++ A).length := NatSet.length_toList_le fun v hv => by
    simp only [List.mem_append, NatSet.mem_toList, mem_words_iff] at hv ⊢
    grind
  have addr := NatSet.length_toList_le h.2
  rw [length, List.map_congr_left (g := fun _ => 1) fun v hv => by rw [Nat.div_eq_of_lt (short v (h.2 v hv))]]
  simp at *; omega

@[simp] public theorem decode_mem (D : Store) : (decode D).mem = D.mem := rfl

/-- With at most four parameters, the code sees the start store itself. -/
public theorem decode_start {ps : List ℕ} (h : ps.length ≤ 4) (input : List Word) :
    decode (.start ps input) = .start ps input := by
  simp only [decode, Store.start, Store.mk.injEq, and_true, true_and]
  funext a; unfold areg; split
  · rfl
  · rw [writeAt_outside _ _ _ (.inr (by omega)), writeAt_outside _ _ _ (.inr (by omega))]

public theorem areg_injective : Function.Injective areg := fun a b => by unfold areg; grind

public theorem Pool.Loaded.dop (h : p.Loaded D) {x : DOp} (hx : x.pool ⊆ p) :
    D.regs x.lower = x.eval (decode D).regs := by
  cases x with
  | reg => rfl
  | lit w => exact (h.data _ (hx.1 _ (NatSet.mem_single.2 rfl))).trans (BitVec.ofNat_toNat ..) |>.trans (by simp)

public theorem Pool.Loaded.aop (h : p.Loaded D) {b : AOp} (hb : b.pool ⊆ p) :
    D.aregs b.lower = b.eval (decode D).aregs := by
  cases b with
  | reg => rfl
  | lit v => exact h.addr _ (hb.2 _ (NatSet.mem_single.2 rfl))

public theorem decode_setReg (D : Store) (d : ℕ) (w : Word) :
    decode { D with regs := writeAt D.regs (2 * d) [w] } = (decode D).setReg d w := by
  simp only [decode, Store.setReg, writeAt_single_eq_update, Store.mk.injEq, and_true]; funext; grind

public theorem decode_setAddr (D : Store) (a v : ℕ) :
    decode { D with aregs := writeAt D.aregs (areg a) [v] } = (decode D).setAddr a v := by
  simp only [decode, Store.setAddr, writeAt_single_eq_update, Store.mk.injEq, and_true, true_and]
  funext; simp [Function.update_apply, areg_injective.eq_iff]

public theorem Pool.Loaded.setReg (h : p.Loaded D) (d : ℕ) (w : Word) :
    p.Loaded { D with regs := writeAt D.regs (2 * d) [w] } :=
  ⟨fun v hv => (writeAt_single_ne _ (by omega) _).trans (h.data v hv), h.addr⟩

public theorem Pool.Loaded.write (h : p.Loaded D) {v : ℕ} {ws : List Word} : p.Loaded (D.write v ws) := ⟨h.data, h.addr⟩

theorem Pool.Loaded.setAddr (h : p.Loaded D) (a v : ℕ) : p.Loaded { D with aregs := writeAt D.aregs (areg a) [v] } :=
  ⟨h.data, fun v hv => (writeAt_single_ne _ (by unfold areg; grind) _).trans (h.addr v hv)⟩

public theorem Pool.Loaded.atom (h : p.Loaded D) {u : Atom} (hu : u.pool ⊆ p) :
    decode (u.lower.act D) = u.act (decode D) ∧ u.lower.cost D ≤ u.steps (decode D) ∧ p.Loaded (u.lower.act D) := by
  rcases u with ⟨_, _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [Atom.pool, Pool.union_subset] at hu <;>
    simp [Atom.lower, Prog.Atom.act, Prog.Atom.cost, Prog.wt_eq, decode_setReg, decode_setAddr, h.setReg, h.setAddr,
      h.dop, h.aop, hu, Op.eval] <;>
    first | rfl | exact ⟨rfl, rfl⟩ | exact ⟨rfl, h.data, h.addr⟩

end Crypto.Asm
