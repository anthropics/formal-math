/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Stream.Term.Basic
public import QL.Quantum.Registers.Raw

/-! # Terms that are computed in polynomial time and unfold within polynomial bounds -/

public section

namespace QL

/-- Bounds for circuits that are called and not yet constructed. -/
structure Reach : Type where
  /-- the time of a call -/
  time : ℕ
  /-- the bits of the term that a call gives -/
  size : ℕ
  /-- the places on a local tape, and the bits of a shift to the right -/
  width : ℕ
  /-- the nesting of calls -/
  depth : ℕ
  /-- the growth of the terms that wait -/
  stack : ℕ
  /-- the local tapes -/
  tapes : ℕ
  /-- the steps of one operation -/
  pace : ℕ

/-- No calls. -/
instance : Zero Reach := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩

@[simp] theorem Reach.zero_pace : (0 : Reach).pace = 0 := rfl

/-- The bounds `m` of a circuit on top of the bounds `z` of those that it calls. -/
@[expose, reducible] def Reach.over (m z : Reach) : Reach :=
  ⟨max m.time z.time, max m.size z.size, max m.width z.width, m.depth + z.depth, m.stack + z.stack,
    m.tapes + z.tapes, m.pace + z.pace⟩

/-- Bounds that hold for two circuits. -/
@[expose, reducible] def Reach.both (m m' : Reach) : Reach :=
  ⟨max m.time m'.time, max m.size m'.size, max m.width m'.width, max m.depth m'.depth, max m.stack m'.stack,
    max m.tapes m'.tapes, max m.pace m'.pace⟩

/-- All bounds are polynomial. -/
structure Reach.Bd (Γ : Ctx) (m : Γ.ι → Reach) : Prop where
  time : PBd Γ fun i => (m i).time
  size : PBd Γ fun i => (m i).size
  width : PBd Γ fun i => (m i).width
  depth : PBd Γ fun i => (m i).depth
  stack : PBd Γ fun i => (m i).stack
  tapes : PBd Γ fun i => (m i).tapes
  pace : PBd Γ fun i => (m i).pace

theorem Reach.Bd.zero {Γ : Ctx} : Reach.Bd Γ fun _ => 0 := by poly

theorem Reach.Bd.both {Γ : Ctx} {m m' : Γ.ι → Reach} (h : Bd Γ m) (h' : Bd Γ m') : Bd Γ fun i => (m i).both (m' i) :=
  ⟨h.time.max h'.time, h.size.max h'.size, h.width.max h'.width, h.depth.max h'.depth, h.stack.max h'.stack,
    h.tapes.max h'.tapes, h.pace.max h'.pace⟩

open Classical in
theorem Reach.Bd.of_sub {Γ : Ctx} {R : Γ.ι → Prop} {m : (Γ.sub R).ι → Reach} (h : Bd (Γ.sub R) m) :
    Bd Γ fun i => if r : R i then m ⟨i, r⟩ else 0 := by
  have part {f : Reach → ℕ} (zero : f 0 = 0) (hf : PBd (Γ.sub R) fun p => f (m p)) :
      PBd Γ fun i => f (if r : R i then m ⟨i, r⟩ else 0) := hf.of_sub.of_le fun i => by split <;> simp [zero]
  exact ⟨part rfl h.time, part rfl h.size, part rfl h.width, part rfl h.depth, part rfl h.stack, part rfl h.tapes,
    part rfl h.pace⟩

local_rules [le] Reach.Bd

@[simp] theorem Reach.zero_over (z : Reach) : Reach.over 0 z = z :=
  show Reach.over ⟨0, 0, 0, 0, 0, 0, 0⟩ z = z by simp [Reach.over]

@[simp] theorem Reach.over_zero (m : Reach) : m.over 0 = m :=
  show m.over ⟨0, 0, 0, 0, 0, 0, 0⟩ = m by simp [Reach.over]

/-- The term unfolds within the bounds `z`. -/
abbrev Tm.Within (z : Reach) : Tm → List Ins → ℕ → Prop := Tm.Unf z.time z.size z.width z.depth z.stack z.tapes

theorem Tm.Within.left {m m' z : Reach} {t l n} (h : Within (m.over z) t l n) :
    Within ((m.both m').over z) t l n := by
  refine h.mono ?_ ?_ ?_ ?_ ?_ ?_ le_rfl <;> dsimp only <;> omega

theorem Tm.Within.right {m m' z : Reach} {t l n} (h : Within (m'.over z) t l n) :
    Within ((m.both m').over z) t l n := by
  refine h.mono ?_ ?_ ?_ ?_ ?_ ?_ le_rfl <;> dsimp only <;> omega

/-- A term is computed that unfolds to `l i`, with `q i` steps for each of `N i + 1` operations and `H i` steps for the
calls of circuits with the bounds `Z i`. -/
@[expose] def Unfolds (Γ : Ctx) (Z : Γ.ι → Reach) (H N q : Γ.ι → ℕ) (l : Γ.ι → List Ins) : Prop :=
  ∃ (P : Γ.ι → Tm) (m : Γ.ι → Reach), Poly Γ P ∧ Reach.Bd Γ m ∧
    ∀ i, Tm.Within ((m i).over (Z i)) (P i) (l i) ((N i + 1) * q i + H i)

namespace Unfolds

variable {Γ : Ctx} {Z : Γ.ι → Reach} {H H' N N' q q' : Γ.ι → ℕ} {l l' : Γ.ι → List Ins}

/-- The number of steps may be counted in another way. -/
theorem steps (h : Unfolds Γ Z H N q l) (le : ∀ i, (N i + 1) * q i + H i ≤ (N' i + 1) * q' i + H' i) :
    Unfolds Γ Z H' N' q' l :=
  have ⟨P, m, hP, hm, h⟩ := h
  ⟨P, m, hP, hm, fun i => (h i).steps (le i)⟩

theorem mono (h : Unfolds Γ Z H N q l) (hH : ∀ i, H i ≤ H' i) (hN : ∀ i, N i ≤ N' i) (hq : ∀ i, q i ≤ q' i) :
    Unfolds Γ Z H' N' q' l := h.steps fun i => by gcongr; exacts [hN i, hq i, hH i]

local_rules [congr, le, share] Unfolds

theorem length_le (h : Unfolds Γ Z H N q l) (i) : (l i).length ≤ (N i + 1) * q i + H i :=
  have ⟨_, _, _, _, h⟩ := h
  (h i).length_le

/-- A term without calls of unknown circuits. -/
theorem intro {P : Γ.ι → Tm} {τ b v d x u : Γ.ι → ℕ} (hP : Poly Γ P) (hτ : PBd Γ τ) (hb : PBd Γ b) (hv : PBd Γ v)
    (hd : PBd Γ d) (hx : PBd Γ x) (hu : PBd Γ u)
    (h : ∀ i, Tm.Unf (τ i) (b i) (v i) (d i) (x i) (u i) (P i) (l i) ((N i + 1) * q i)) : Unfolds Γ Z H N q l :=
  ⟨P, fun i => ⟨τ i, b i, v i, d i, x i, u i, 0⟩, hP, ⟨hτ, hb, hv, hd, hx, hu, .const 0⟩, fun i =>
    (h i).mono (le_max_left ..) (le_max_left ..) (le_max_left ..) le_self_add le_self_add le_self_add le_self_add⟩

theorem elim (h : Unfolds Γ (fun _ => 0) (fun _ => 0) N q l) : ∃ (P : Γ.ι → Tm) (m : Γ.ι → Reach),
    Poly Γ P ∧ Reach.Bd Γ m ∧ ∀ i, Tm.Within (m i) (P i) (l i) ((N i + 1) * q i) :=
  have ⟨P, m, hP, hm, h⟩ := h
  ⟨P, m, hP, hm, fun i => Reach.over_zero (m i) ▸ h i⟩

theorem slack (h : Unfolds Γ (fun _ => 0) (fun _ => 0) N q l) : Unfolds Γ Z H N q l :=
  have ⟨_, _, hP, hm, h⟩ := h.elim
  intro hP hm.time hm.size hm.width hm.depth hm.stack hm.tapes h

theorem gates_of_lt {C : Γ.ι → Circ Wire} {u v : Γ.ι → ℕ} (hC : Poly Γ C) (hu : PBd Γ u) (hv : PBd Γ v)
    (low : ∀ i, ∀ w ∈ (C i).wires, w.tape < u i ∧ w.pos < v i) :
    Unfolds Γ Z (fun _ => 0) N (fun _ => 1) fun i => [.gates (C i)] :=
  intro hC.tm_gates (.const 0) (.const 0) hv (.const 0) (.const 0) hu fun i => Nat.mul_one _ ▸ .gates (low i)

theorem gates {C : Γ.ι → Circ Wire} (hC : Wired Γ C) :
    Unfolds Γ Z (fun _ => 0) N (fun _ => 1) fun i => [.gates (C i)] :=
  have ⟨_, _, _, hT, hL, _, box⟩ := hC.box
  gates_of_lt hC.poly hT hL fun i => (box i).1

private theorem leaf {t : Tm} {l : List Ins} (h : ∀ n, Tm.Unf 0 0 0 0 0 0 t l (n + 1)) :
    Unfolds Γ Z (fun _ => 0) N (fun _ => 1) fun _ => l :=
  intro (.const t) (.const 0) (.const 0) (.const 0) (.const 0) (.const 0) (.const 0) fun _ => Nat.mul_one _ ▸ h _

theorem skip : Unfolds Γ Z (fun _ => 0) N (fun _ => 1) fun _ => [.gates []] := leaf fun _ => .skip

theorem swapAt {z : Γ.ι → Option ℕ} (hz : Poly Γ z) :
    Unfolds Γ Z (fun _ => 0) N (fun _ => 1) fun i => [.swap (z i) 1] :=
  intro hz.tm_swap (.const 0) (.const 0) (.const 0) (.const 0) (.const 0) (.const 0) fun _ => Nat.mul_one _ ▸ .swap

theorem swap (z : Option ℕ) : Unfolds Γ Z (fun _ => 0) N (fun _ => 1) fun _ => [.swap z 1] := swapAt (.const z)
theorem move (fwd : Bool) : Unfolds Γ Z (fun _ => 0) N (fun _ => 1) fun _ => [.move fwd] := leaf fun _ => .move

theorem observe : Unfolds Γ Z (fun _ => 0) N (fun _ => 1) fun _ => [.observe] := leaf fun _ => .observe

theorem seq (h : Unfolds Γ Z H N q l) (h' : Unfolds Γ Z H' N q' l') :
    Unfolds Γ Z (fun i => H i + H' i) N (fun i => q i + q' i + 1) fun i => l i ++ l' i :=
  have ⟨_, _, hP, hm, h⟩ := h
  have ⟨_, _, hP', hm', h'⟩ := h'
  ⟨_, _, hP.tm_seq hP', hm.both hm', fun i => ((h i).left.seq (h' i).right).steps (by simp only [mul_add]; omega)⟩

theorem adj (h : Unfolds Γ Z H N q l) : Unfolds Γ Z H N (fun i => q i + 1) fun i => Ins.adj (l i) :=
  have ⟨_, m, hP, hm, h⟩ := h
  ⟨_, m, hP.tm_adj, hm, fun i => (h i).adj.steps (by simp only [mul_add]; omega)⟩

theorem mute (h : Unfolds Γ Z H N q l) : Unfolds Γ Z H N (fun i => q i + 2) fun i => (l i).map Ins.mute :=
  h.adj.adj.congr fun _ => Ins.adj_adj

/-- `s` tapes further up and `o` cells further to the right. -/
theorem lift (h : Unfolds Γ Z H N q l) (s : ℕ) {o : Γ.ι → ℕ} (ho : Poly Γ o := by exact .const _) :
    Unfolds Γ Z H N (fun i => q i + 1) fun i => (l i).map (.lift s (o i)) :=
  have ⟨_, m, hP, hm, h⟩ := h
  ⟨_, fun i => { m i with tapes := (m i).tapes + s, width := max (m i).width (leafCount (o i)) },
    ((Poly.const (UnaryNumber.mk s)).mk ho).tm_lift hP,
    { hm with tapes := hm.tapes.add (.const s), width := hm.width.max ho.leafCount }, fun i =>
    (((h i).mono le_rfl le_rfl (max_le_max_right _ (le_max_left ..)) le_rfl le_rfl le_rfl le_rfl).lift
      (Nat.size_le.1 ((size_lt_leafCount _).le.trans (le_max_of_le_left (le_max_right ..)))).le).mono
        le_rfl le_rfl le_rfl le_rfl le_rfl (Nat.add_right_comm ..).le (by simp only [mul_add]; omega)⟩

/-- Two tapes further up and `o` cells further to the right, between a circuit and its inverse. -/
theorem wrap (h : Unfolds Γ Z H N q l) {D : Γ.ι → Circ Wire} (hD : Wired Γ D) (o : ℕ := 0) :
    Unfolds Γ Z H N (fun i => q i + 5) fun i => .gates (D i) :: ((l i).map (.lift 2 o) ++ [.gates (D i).adj]) :=
  ((gates hD).seq ((h.lift 2).seq (gates hD.adj))).mono (by simp) (fun _ => le_rfl) fun _ => by omega

/-- The terms for the values of a small object, within common bounds. -/
theorem of_ext {α : Γ.ι → Type} [∀ i, Enc (α i)] {R : ∀ i, α i → Prop} {H N q : (Γ.ext α R).ι → ℕ}
    {l : (Γ.ext α R).ι → List Ins} (h : Unfolds (Γ.ext α R) (fun p => Z p.1) H N q l) (small : Small Γ α R) :
    ∃ (P : (Γ.ext α R).ι → Tm) (m : Γ.ι → Reach), Poly (Γ.ext α R) P ∧ Reach.Bd Γ m ∧
      ∀ p, Tm.Within ((m p.1).over (Z p.1)) (P p) (l p) ((N p + 1) * q p + H p) := by
  obtain ⟨P, _, hP, hm, h⟩ := h
  obtain ⟨τ, hτ, time⟩ := hm.time.of_ext small
  obtain ⟨b, hb, size⟩ := hm.size.of_ext small
  obtain ⟨v, hv, width⟩ := hm.width.of_ext small
  obtain ⟨d, hd, depth⟩ := hm.depth.of_ext small
  obtain ⟨x, hx, stack⟩ := hm.stack.of_ext small
  obtain ⟨u, hu, tapes⟩ := hm.tapes.of_ext small
  exact ⟨P, fun i => ⟨τ i, b i, v i, d i, x i, u i, 0⟩, hP, ⟨hτ, hb, hv, hd, hx, hu, .const 0⟩, fun p => (h p).mono
    (max_le_max_right _ (time _ _ p.2.2)) (max_le_max_right _ (size _ _ p.2.2)) (max_le_max_right _ (width _ _ p.2.2))
    (Nat.add_le_add_right (depth _ _ p.2.2) _) (Nat.add_le_add_right (stack _ _ p.2.2) _)
    (Nat.add_le_add_right (tapes _ _ p.2.2) _) le_rfl⟩

/-- Polynomial factors are not counted. -/
theorem absorb {p : Γ.ι → ℕ} (h : Unfolds Γ Z H N q l) (hN : ∀ i, N i ≤ p i * (N' i + 1)) :
    Unfolds Γ Z H N' (fun i => (p i + 1) * q i) l :=
  h.steps fun i => Nat.add_le_add_right ((Nat.mul_le_mul_right _ (show N i + 1 ≤ (N' i + 1) * (p i + 1) by
    have := hN i; nlinarith)).trans_eq (mul_assoc ..)) _

/-- The call of a program that is computed, on an argument that is computed. -/
theorem call {c x : Γ.ι → BinaryTree} {m : Γ.ι → Reach} (hc : Poly Γ c) (hx : Poly Γ x) (hm : Reach.Bd Γ m)
    (h : ∀ i, Tm.Within ((m i).over (Z i)) (.call (c i) (x i)) (l i) ((N i + 1) * q i + H i)) : Unfolds Γ Z H N q l :=
  ⟨_, m, hc.tm_call hx, hm, h⟩

open Classical in
/-- Only one of two terms is computed. -/
theorem dite {R : Γ.ι → Prop} (hR : Poly Γ R) {l : (Γ.sub R).ι → List Ins} {l' : (Γ.sub fun i => ¬R i).ι → List Ins}
    (h : Unfolds (Γ.sub R) (fun p => Z p.1) (fun p => H p.1) (fun p => N p.1) (fun p => q p.1) l)
    (h' : Unfolds (Γ.sub fun i => ¬R i) (fun p => Z p.1) (fun p => H p.1) (fun p => N p.1) (fun p => q p.1) l') :
    Unfolds Γ Z H N q fun i => if r : R i then l ⟨i, r⟩ else l' ⟨i, r⟩ := by
  obtain ⟨P, m, hP, hm, h⟩ := h
  obtain ⟨P', m', hP', hm', h'⟩ := h'
  refine ⟨_, _, Poly.dite (f := fun i r => P ⟨i, r⟩) (g := fun i r => P' ⟨i, r⟩) hR hP hP',
    hm.of_sub.both hm'.of_sub, fun i => ?_⟩
  by_cases r : R i <;> simp only [r, dite_true, dite_false, not_true, not_false_eq_true]
  exacts [(h ⟨i, r⟩).left, (h' ⟨i, r⟩).right]

end Unfolds

end QL
