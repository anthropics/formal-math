/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Core.Bounded
public import QL.Tree.Machine

/-! # Trees that are computed in polynomial time; one context is computed from another -/

public section

namespace QL

open QL.BinaryTree

/-- One program computes `out i` from `Γ.inp i` in polynomial time. -/
@[expose] def Computes (Γ : Ctx) (out : Γ.ι → BinaryTree) : Prop :=
  ∃ᵈ c, ∃ t, PBd Γ t ∧ ∀ i, Eval c (Γ.inp i) (out i) (t i)

/-- … and the result has polynomial size. -/
structure PolyT (Γ : Ctx) (out : Γ.ι → BinaryTree) : Prop where
  computes : Computes Γ out
  size : PBd Γ fun i => (out i).size

/-- From the situation `j` of `Δ` the situation `φ j` of `Γ` is computed, and bounds carry over. -/
structure Ctx.Le (Δ Γ : Ctx) (φ : Δ.ι → Γ.ι) : Prop where
  inp : Computes Δ fun j => Γ.inp (φ j)
  bounds : Δ.Bounds Γ φ

variable {Γ Δ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {P : ∀ i, α i → Prop} {R R' : Γ.ι → Prop}

theorem PBd.le {n : Δ.ι → ℕ} (h : PBd Δ n) {φ : Γ.ι → Δ.ι} (hφ : Γ.Le Δ φ) : PBd Γ fun i => n (φ i) := h.along hφ.bounds

theorem Ctx.Le.of_sz {φ : Δ.ι → Γ.ι} (h : Computes Δ fun j => Γ.inp (φ j)) (h' : PBd Δ fun j => Γ.sz (φ j)) :
    Δ.Le Γ φ := ⟨h, .of_sz h'⟩

namespace Computes

variable {a b : Γ.ι → BinaryTree}

theorem inp : Computes Γ Γ.inp := ⟨_, _, .const 1, fun _ => .id⟩
theorem const (t : BinaryTree) : Computes Γ fun _ => t := ⟨_, _, .const 1, fun _ => .quote⟩
theorem cons : Computes Γ a → Computes Γ b → Computes Γ fun i => a i ⫶ b i := fun ⟨_, _, h, e⟩ ⟨_, _, g, e'⟩ =>
  ⟨_, _, (h.add g).add (.const 3), fun i => (e i).pair (e' i)⟩
theorem hd : Computes Γ a → Computes Γ fun i => (a i).hd := fun ⟨_, _, h, e⟩ =>
  ⟨_, _, (h.add (.const 1)).add (.const 1), fun i => (e i).comp .fst⟩
theorem tl : Computes Γ a → Computes Γ fun i => (a i).tl := fun ⟨_, _, h, e⟩ =>
  ⟨_, _, (h.add (.const 1)).add (.const 1), fun i => (e i).comp .snd⟩

theorem le {out : Δ.ι → BinaryTree} (h : Computes Δ out) {φ : Γ.ι → Δ.ι} (hφ : Γ.Le Δ φ) :
    Computes Γ fun i => out (φ i) :=
  have ⟨_, _, h, e⟩ := h; have ⟨_, _, g, e'⟩ := hφ.1
  ⟨_, _, (g.add (h.le hφ)).add (.const 1), fun i => (e' i).comp (e (φ i))⟩

theorem via {out : Δ.ι → BinaryTree} (h : Computes Δ out) (φ : Γ.ι → Δ.ι) (hφ : Computes Γ fun i => Δ.inp (φ i))
    (hs : PBd Γ fun i => Δ.sz (φ i)) : Computes Γ fun i => out (φ i) := h.le (.of_sz hφ hs)

theorem congr (h : Computes Γ a) (e : ∀ i, a i = b i) : Computes Γ b := funext e ▸ h

section
variable {ι : Type} {π : ι → Γ.ι} {v : ι → BinaryTree} {m : ι → ℕ}

/-- The same program, on the same input. -/
theorem pull (h : Computes Γ a) (π : ι → Γ.ι) : Computes (Γ.pull π fun p => Γ.inp (π p)) fun p => a (π p) :=
  have ⟨_, _, h, e⟩ := h; ⟨_, _, h.pull π, fun p => e (π p)⟩

theorem older (h : Computes Γ a) : Computes (Γ.over π (fun p => Γ.inp (π p)) m) fun p => a (π p) :=
  have ⟨_, _, h, e⟩ := h; ⟨_, _, h.older, fun p => e (π p)⟩

/-- What is given beside the input is not read. -/
theorem beside (h : Computes Γ a) : Computes (Γ.over π (fun p => Γ.inp (π p) ⫶ v p) m) fun p => a (π p) :=
  have ⟨_, _, h, e⟩ := h; ⟨_, _, ((PBd.const 1).add h.older).add (.const 1), fun p => Eval.fst.comp (e (π p))⟩

end

theorem weakenSub (h : Computes Γ a) : Computes (Γ.sub R) fun p => a p.1 := h.pull _

theorem weaken (h : Computes Γ a) : Computes (Γ.ext α P) fun p => a p.1 := h.beside

/-- A case distinction on whether `c i` is `nil`. -/
theorem cond {c out : Γ.ι → BinaryTree} (hc : Computes Γ c) (hR : TellsApart c R R')
    (h : Computes (Γ.sub R) fun p => out p.1) (h' : Computes (Γ.sub R') fun p => out p.1) : Computes Γ out := by
  obtain ⟨c₀, _, t, e⟩ := hc.cons inp
  obtain ⟨f, _, t₁, e₁⟩ := h
  obtain ⟨g, _, t₂, e₂⟩ := h'
  refine ⟨comp c₀ (.cond g f), _, (t.add ((t₁.of_sub.max t₂.of_sub).add (.const 1))).add (.const 1), fun i => ?_⟩
  refine (e i).comp ?_
  dsimp only
  obtain ⟨h, hi⟩ | ⟨h, hi⟩ := hR i
  · cases e : c i with
    | nil => exact (hi e).elim
    | cons => exact (Eval.cond_cons (e₁ ⟨i, h⟩)).mono (by rw [dite_eq_left h]; omega)
  · rw [hi]; exact (Eval.cond_nil (e₂ ⟨i, h⟩)).mono (by rw [dite_eq_left h]; omega)

theorem ifNil {c : Γ.ι → BinaryTree} (hc : Computes Γ c) (ha : Computes Γ a) (hb : Computes Γ b) :
    Computes Γ fun i => if c i = nil then a i else b i :=
  hc.cond (.self c) (hb.weakenSub.congr fun p => (ite_eq_right p.2).symm)
    (ha.weakenSub.congr fun p => (ite_eq_left p.2).symm)

end Computes

namespace PolyT

variable {a b : Γ.ι → BinaryTree}

theorem const (t : BinaryTree) : PolyT Γ fun _ => t := ⟨.const t, .const _⟩
theorem cons (h : PolyT Γ a) (h' : PolyT Γ b) : PolyT Γ fun i => a i ⫶ b i := ⟨h.1.cons h'.1, h.2.add h'.2⟩
theorem hd (h : PolyT Γ a) : PolyT Γ fun i => (a i).hd := ⟨h.1.hd, h.2.of_le fun _ => size_hd _⟩
theorem tl (h : PolyT Γ a) : PolyT Γ fun i => (a i).tl := ⟨h.1.tl, h.2.of_le fun _ => size_tl _⟩
theorem congr (h : PolyT Γ a) (e : ∀ i, a i = b i) : PolyT Γ b := funext e ▸ h

theorem le {out : Δ.ι → BinaryTree} (h : PolyT Δ out) {φ : Γ.ι → Δ.ι} (hφ : Γ.Le Δ φ) : PolyT Γ fun i => out (φ i) :=
  ⟨h.1.le hφ, h.2.le hφ⟩

/-- The same program and the same bounds, in situations that look the same. -/
theorem same {out : Δ.ι → BinaryTree} (h : PolyT Δ out) (φ : Γ.ι → Δ.ι) (e : ∀ i, Γ.inp i = Δ.inp (φ i))
    (e' : ∀ i, Γ.parts.vars i = Δ.parts.vars (φ i)) : PolyT Γ fun i => out (φ i) :=
  have ⟨c, t, ⟨d, hd⟩, h₁⟩ := h.1; have ⟨z, hz⟩ := h.2
  ⟨⟨c, fun i => t (φ i), ⟨d, fun i => e' i ▸ hd (φ i)⟩, fun i => e i ▸ h₁ (φ i)⟩, z, fun i => e' i ▸ hz (φ i)⟩

theorem via {out : Δ.ι → BinaryTree} (h : PolyT Δ out) (φ : Γ.ι → Δ.ι) (hφ : Computes Γ fun i => Δ.inp (φ i))
    (hs : PBd Γ fun i => Δ.sz (φ i)) : PolyT Γ fun i => out (φ i) := h.le (.of_sz hφ hs)

theorem cond {c out : Γ.ι → BinaryTree} (hc : Computes Γ c) (hR : TellsApart c R R')
    (h : PolyT (Γ.sub R) fun p => out p.1) (h' : PolyT (Γ.sub R') fun p => out p.1) : PolyT Γ out :=
  ⟨hc.cond hR h.1 h'.1, .cases hR.cover h.2 h'.2⟩

end PolyT

namespace Ctx.Le

variable {Θ : Ctx} {φ : Γ.ι → Δ.ι}

theorem refl : Γ.Le Γ fun i => i := ⟨.inp, .refl⟩

section
variable {ι : Type} {inp : ι → BinaryTree} {m : ι → ℕ}

/-- What is computed from the new input, with bounds that hold in `Γ`. -/
theorem pull {π : ι → Γ.ι} (h : Γ.Le Δ φ) (hi : Computes (Γ.pull π inp) fun p => Δ.inp (φ (π p))) :
    (Γ.pull π inp).Le Δ fun p => φ (π p) := ⟨hi, h.bounds.pull π⟩
theorem ofOver {π : ι → Γ.ι} (h : Γ.Le Δ φ) (hi : Computes (Γ.over π inp m) fun p => Δ.inp (φ (π p))) :
    (Γ.over π inp m).Le Δ fun p => φ (π p) := ⟨hi, h.bounds.older⟩

/-- The new input is computed, and the further part is bounded. -/
theorem toPull {π : ι → Δ.ι} {ψ : Γ.ι → ι} (h : Γ.Le Δ fun j => π (ψ j)) (hi : Computes Γ fun j => inp (ψ j)) :
    Γ.Le (Δ.pull π inp) ψ := ⟨hi, h.bounds⟩
theorem toOver {π : ι → Δ.ι} {ψ : Γ.ι → ι} (h : Γ.Le Δ fun j => π (ψ j)) (hi : Computes Γ fun j => inp (ψ j))
    (hm : PBd Γ fun j => m (ψ j)) : Γ.Le (Δ.over π inp m) ψ := ⟨hi, h.bounds.toOver hm⟩

end

theorem ext (h : Γ.Le Δ φ) : (Γ.ext α P).Le Δ fun p => φ p.1 := h.ofOver h.1.weaken
theorem sub (h : Γ.Le Δ φ) : (Γ.sub R).Le Δ fun p => φ p.1 := h.pull h.1.weakenSub

theorem trans {ρ : Θ.ι → Γ.ι} (h : Θ.Le Γ ρ) (h' : Γ.Le Δ φ) : Θ.Le Δ fun j => φ (ρ j) :=
  ⟨h'.inp.le h, h.bounds.trans h'.bounds⟩

/-- Each part of the size is at most the part at the same place. -/
theorem of_parts (h : Computes Γ fun i => Δ.inp (φ i))
    (parts : ∀ i, List.Forall₂ (· ≤ ·) (Δ.parts.vars (φ i)) (Γ.parts.vars i)) : Γ.Le Δ φ := ⟨h, .of_parts parts⟩

/-- The hypothesis is known to hold. -/
theorem toSub {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) (h : ∀ j, R (φ j)) : Δ.Le (Γ.sub R) fun j => ⟨φ j, h j⟩ :=
  toPull hφ hφ.inp

end Ctx.Le

end QL
