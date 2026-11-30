/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Act
public import QL.Data.Basic.Prefix
public import QL.Data.Ring.Bits
public import QL.Poly.Given.Arguments
import QL.Poly.Given.Held

/-! # Gates and circuits are constructed in polynomial time -/

public section

namespace QL

open QL.BinaryTree

instance {ι : Type} [Enc ι] : Enc (Gate ι) := ⟨fun
  | .h i => ofUnary 0 ⫶ enc i
  | .t i => ofUnary 1 ⫶ enc i
  | .xor c fuel ins outs => ofUnary 2 ⫶ c ⫶ ofUnary fuel ⫶ enc ins ⫶ enc outs
  | .ext f b ins outs => ofUnary 3 ⫶ enc f ⫶ enc b ⫶ enc ins ⫶ enc outs
  | .ccx cs t => ofUnary 4 ⫶ allCode ⫶ ofUnary 20 ⫶ enc cs ⫶ enc [t]⟩

instance {ι : Type} [Enc ι] [Enc.Injective ι] : Enc.Injective (Gate ι) := ⟨fun a b h => by
  cases a <;> cases b <;> injection h with h₁ h₂ <;> cases BinaryTree.ofUnary_injective h₁
  iterate 2 exact congrArg _ (Enc.Injective.inj h₂)
  all_goals simp only [BinaryTree.cons.injEq, BinaryTree.ofUnary_injective.eq_iff] at h₂
  · rw [h₂.1, h₂.2.1, Enc.Injective.inj h₂.2.2.1, Enc.Injective.inj h₂.2.2.2]
  · rw [Enc.Injective.inj h₂.1, Enc.Injective.inj h₂.2.1, Enc.Injective.inj h₂.2.2.1, Enc.Injective.inj h₂.2.2.2]
  · rw [Enc.Injective.inj h₂.2.2.1, List.singleton_injective (Enc.Injective.inj h₂.2.2.2)]⟩

theorem Gate.leafCount_le_of_mem_wires {ι : Type} [Enc ι] {g : Gate ι} {w} (h : w ∈ g.wires) :
    leafCount w ≤ leafCount g := by
  cases g with
  | xor _ _ ins outs | ext _ _ ins outs =>
    change _ ≤ _ + (_ + (_ + (leafCount ins + leafCount outs)))
    rcases List.mem_append.1 h with h | h <;> have := leafCount_le_of_mem h <;> omega
  | ccx cs t =>
    change _ ≤ _ + (_ + (_ + (leafCount cs + leafCount [t])))
    rcases List.mem_append.1 h with h | h <;> have := leafCount_le_of_mem h <;> omega
  | _ => exact List.mem_singleton.1 h ▸ Nat.le_add_left ..

instance : Enc Job := ⟨Job.raw⟩

theorem Job.raw_eq (J : Job) : J.raw = enc (UnaryNumber.mk J.w, Circ.on J.gates fun i => UnaryNumber.mk i) := by
  rw [enc_mk, enc_eq_list, Circ.on, List.map_map]
  refine congrArg (_ ⫶ list ·) (List.map_congr_left fun g _ => ?_)
  cases g with
  | xor | ext | ccx =>
    change _ = _ ⫶ _ ⫶ _ ⫶ enc _ ⫶ enc _
    simp only [enc_eq_list, List.map_map]
    rfl
  | _ => rfl

/-- The five kinds of gates. -/
@[expose] def Gate.view {ι : Type} : Gate ι →
    ι ⊕ ι ⊕ (BinaryTree × UnaryNumber × List ι × List ι) ⊕ (Foreign × Bool × List ι × List ι) ⊕ List ι × ι
  | .h i => .inl i
  | .t i => .inr (.inl i)
  | .xor c fuel ins outs => .inr (.inr (.inl (c, ⟨fuel⟩, ins, outs)))
  | .ext f b ins outs => .inr (.inr (.inr (.inl (f, b, ins, outs))))
  | .ccx cs i => .inr (.inr (.inr (.inr (cs, i))))

private theorem Gate.wires_of_view {ι : Type} {g : Gate ι} {x} (h : g.view = x) : g.wires = x.elim ([·]) (Sum.elim ([·])
    (Sum.elim (fun x => x.2.2.1 ++ x.2.2.2) (Sum.elim (fun x => x.2.2.1 ++ x.2.2.2) fun x => x.1 ++ [x.2]))) := by
  cases g <;> cases h <;> rfl

/-- The parts of the gate, if it is foreign. -/
@[expose] def Gate.foreign? {ι : Type} : Gate ι → Option (Foreign × Bool × List ι × List ι)
  | .ext f b ins outs => some (f, b, ins, outs)
  | _ => .none

/-- A foreign gate is replaced by its inverse. -/
private def Gate.swapped {ι : Type} : Gate ι → Gate ι
  | .ext f b ins outs => .ext f (!b) ins outs
  | g => g

private theorem Gate.leafCount_swapped {ι : Type} [Enc ι] (g : Gate ι) : leafCount g.swapped ≤ 2 * leafCount g := by
  cases g with
  | ext f b ins outs =>
    change _ + (_ + (leafCount (!b) + _)) ≤ 2 * (_ + (_ + (leafCount b + _)))
    cases b <;> simp [leafCount] <;> omega
  | _ => exact Nat.le_mul_of_pos_left _ two_pos

namespace Poly

variable {Γ : Ctx} {ι κ : Γ.ι → Type} [∀ i, Enc (ι i)] [∀ i, Enc (κ i)] {a : ∀ i, ι i} {C : ∀ i, Circ (ι i)}
  {m n : Γ.ι → ℕ} {v : Γ.ι → BinaryTree}

@[poly] theorem gate_h (ha : Poly Γ a) : Poly Γ fun i => Gate.h (a i) := (PolyT.const _).cons ha
@[poly] theorem gate_t (ha : Poly Γ a) : Poly Γ fun i => Gate.t (a i) := (PolyT.const _).cons ha
@[poly] theorem gate_xor {ins outs : ∀ i, List (ι i)} (hc : Poly Γ v) (hn : PolyU Γ n) (hi : Poly Γ ins)
    (ho : Poly Γ outs) : Poly Γ fun i => Gate.xor (v i) (n i) (ins i) (outs i) :=
  (PolyT.const _).cons (PolyT.cons hc (PolyT.cons hn (PolyT.cons hi ho)))

@[poly] theorem gate_ext {f : Γ.ι → Foreign} {b : Γ.ι → Bool} {ins outs : ∀ i, List (ι i)} (hf : Poly Γ f)
    (hb : Poly Γ b) (hi : Poly Γ ins) (ho : Poly Γ outs) : Poly Γ fun i => Gate.ext (f i) (b i) (ins i) (outs i) :=
  (PolyT.const _).cons (PolyT.cons hf (PolyT.cons hb (PolyT.cons hi ho)))

@[poly] theorem gate_ccx {cs : ∀ i, List (ι i)} (hc : Poly Γ cs) (ha : Poly Γ a) :
    Poly Γ fun i => Gate.ccx (cs i) (a i) :=
  (PolyT.const _).cons ((PolyT.const _).cons ((PolyT.const _).cons (PolyT.cons hc (ha.cons nil))))

@[poly] theorem gate_view {g : ∀ i, Gate (ι i)} (hg : Poly Γ g) : Poly Γ fun i => (g i).view := by
  have kind := hg.enc.val_hd
  have parts := hg.enc.val_tl
  have right := const (Γ := Γ) (.nil ⫶ .nil : BinaryTree)
  have left := (const (Γ := Γ) BinaryTree.nil).val_cons parts
  have last := right.val_cons (parts.val_tl.val_tl.val_hd.val_cons parts.val_tl.val_tl.val_tl.val_hd)
  exact (kind.val_eq_nil.ite' left (right.val_cons (kind.val_tl.val_eq_nil.ite' left (right.val_cons
    (kind.val_tl.val_tl.val_eq_nil.ite' left (right.val_cons
      (kind.val_tl.val_tl.val_tl.val_eq_nil.ite' left last))))))).of_enc fun i => by cases g i <;> rfl

/-- A case distinction on whether the gate is foreign. -/
theorem gate_cases {β : Γ.ι → Type} [∀ i, Enc (β i)] {F G : ∀ i, Gate (ι i) → β i} {g : ∀ i, Gate (ι i)}
    (hg : Poly Γ g) (own : Poly Γ fun i => G i (g i))
    (foreign : Poly (Γ.ext _ fun i x => (g i).foreign? = .some x) fun p =>
      F p.1 (.ext p.2.1.1 p.2.1.2.1 p.2.1.2.2.1 p.2.1.2.2.2))
    (same : ∀ i γ, γ.foreign? = .none → F i γ = G i γ := by rintro _ (_ | _ | _ | _ | _) ⟨⟩ <;> rfl) :
    Poly Γ fun i => F i (g i) := by
  have view := hg.gate_view
  have parts : Poly Γ fun i => (((g i).view.getRight?.bind Sum.getRight?).bind Sum.getRight?).bind Sum.getLeft? := by
    poly
  refine (option_elim (b := fun i => G i (g i)) (f := fun i x => F i (.ext x.1 x.2.1 x.2.2.1 x.2.2.2))
    (parts.congr (a' := fun i => (g i).foreign?) fun i => by cases g i <;> rfl) own.weakenSub foreign).congr fun i => ?_
  generalize g i = γ
  cases γ
  case ext => rfl
  all_goals exact (same i _ rfl).symm

private theorem gate_map {g : ∀ i, Gate (ι i)} {e : ∀ i, ι i → κ i} (hg : Poly Γ g)
    (he : Poly (Γ.ext ι fun i w => w ∈ (g i).wires) fun p => e p.1 p.2.1) : Poly Γ fun i => (g i).map (e i) := by
  have view {i} (g : Gate (ι i)) : g.view.elim (fun w => .h (e i w)) (Sum.elim (fun w => .t (e i w))
      (Sum.elim (fun x => .xor x.1 x.2.1.n (x.2.2.1.map (e i)) (x.2.2.2.map (e i)))
        (Sum.elim (fun x => .ext x.1 x.2.1 (x.2.2.1.map (e i)) (x.2.2.2.map (e i)))
          fun x => .ccx (x.1.map (e i)) (e i x.2)))) = g.map (e i) := by cases g <;> rfl
  have many {Δ : Ctx} {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) {l : ∀ j, List (ι (φ j))} (hl : Poly Δ l)
      (sub : ∀ j, l j ⊆ (g (φ j)).wires) : Poly Δ fun j => (l j).map (e (φ j)) :=
    hl.list_map (he.feed hφ.ext var fun p => sub _ p.2.2)
  refine Poly.congr ?_ fun i => view (g i)
  refine sum_elim (gate_view hg) (gate_h (he.feed Ctx.Le.refl.ext var ?hadamard)) <|
    sum_elim var (gate_t (he.feed Ctx.Le.refl.ext.ext var ?phase)) <|
    sum_elim var (gate_xor var.fst var.snd.fst (many Ctx.Le.refl.ext.ext.ext var.snd.snd.fst ?read)
      (many Ctx.Le.refl.ext.ext.ext var.snd.snd.snd ?written)) <|
    sum_elim var (gate_ext var.fst var.snd.fst (many Ctx.Le.refl.ext.ext.ext.ext var.snd.snd.fst ?controls)
      (many Ctx.Le.refl.ext.ext.ext.ext var.snd.snd.snd ?changed))
      (gate_ccx (many Ctx.Le.refl.ext.ext.ext.ext var.fst ?tested)
        (he.feed Ctx.Le.refl.ext.ext.ext.ext var.snd ?flipped))
  all_goals intro p
  case hadamard => simp [Gate.wires_of_view p.2.2]
  case phase => simp [Gate.wires_of_view (p.1.2.2.trans (congrArg _ p.2.2))]
  case read | written => simp [Gate.wires_of_view (p.1.1.2.2.trans (congrArg _ (p.1.2.2.trans (congrArg _ p.2.2))))]
  all_goals simp [Gate.wires_of_view
    (p.1.1.1.2.2.trans (congrArg _ (p.1.1.2.2.trans (congrArg _ (p.1.2.2.trans (congrArg _ p.2.2))))))]

@[poly] theorem circ_on {e : ∀ i, ι i → κ i} (hC : Poly Γ C)
    (he : Poly (Γ.ext ι fun i w => w ∈ (C i).wires) fun p => e p.1 p.2.1) : Poly Γ fun i => (C i).on (e i) :=
  hC.list_map (gate_map var (he.feed Ctx.Le.refl.ext.ext var fun p => List.mem_flatMap.2 ⟨_, p.1.2.2, p.2.2⟩))

private theorem gate_swapped {g : ∀ i, Gate (ι i)} (hg : Poly Γ g) : Poly Γ fun i => (g i).swapped :=
  hg.gate_cases (F := fun _ => Gate.swapped) (G := fun _ g => g) hg
    (gate_ext var.fst var.snd.fst.bool_not var.snd.snd.fst var.snd.snd.snd)

@[poly] theorem circ_adj (hC : Poly Γ C) : Poly Γ fun i => (C i).adj := by
  have step {i} (g : Gate (ι i)) (x) : (if (QL.enc g).hd = .nil then g :: x else if (QL.enc g).hd.tl = .nil then
      g :: g :: g :: g :: g :: g :: g :: x else g.swapped :: x) = g.inv ++ x := by cases g <;> rfl
  have fold {i} (D x : Circ (ι i)) : D.foldl (fun x g => g.inv ++ x) x = D.adj ++ x := by
    induction D generalizing x <;> simp [Circ.adj_cons, *]
  refine (foldl_inv (f := fun _ x g => g.inv ++ x) (fun _ u x => QL.leafCount x ≤ 7 * QL.leafCount u) hC nil
    (by simp [QL.leafCount]) (fun i u g _ x _ h => ?_) (.of_le ((PBd.const 7).mul hC.leafCount) fun _ _ ⟨_, hu, h⟩ =>
      h.trans (Nat.mul_le_mul_left _ (leafCount_le_of_sublist hu.sublist)))
    (Poly.congr ?_ fun p => step p.2.1.2 p.2.1.1)).congr fun i => (fold ..).trans (List.append_nil _)
  · have append := leafCount_append u [g]
    have swapped := g.leafCount_swapped
    rw [← step]
    split_ifs <;> simp [QL.leafCount] at * <;> omega
  · have g := snd (var (Γ := Γ) (P := fun i (p : Circ (ι i) × Gate (ι i)) =>
      ∃ u v, C i = u ++ p.2 :: v ∧ QL.leafCount p.1 ≤ 7 * QL.leafCount u))
    exact g.enc.val_hd.val_eq_nil.ite' (g.cons var.fst) (g.enc.val_hd.val_tl.val_eq_nil.ite'
      (g.cons (g.cons (g.cons (g.cons (g.cons (g.cons (g.cons var.fst))))))) (g.gate_swapped.cons var.fst))

end Poly

end QL
