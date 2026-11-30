/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Lattice.Near
public import Mathlib.RingTheory.Localization.Submodule
import QL.Data.ZModule.Size
import QL.Poly.Tactic.Reuse.Keep

/-! # Modules over an order, in polynomial time

A module `X` over an order `O` is written by a basis of its additive group `X.restrictScalars ℤ`. Spans and products
are one operation, `I • X`. -/

public section

namespace QL

open Matrix Module Submodule
open scoped Pointwise

section Span

variable {O A V ι κ : Type} [CommRing O] [CommRing A] [Algebra O A] [AddCommGroup V] [Module A V] [Module O V]
  [IsScalarTower O A V] {I : Submodule O A} {X : Submodule O V} {u : ι → A} {v : κ → V}

theorem span_eq_of_span_int {s : Set V} (h : span ℤ s = X.restrictScalars ℤ) : span O s = X := by
  rw [← span_span_of_tower ℤ, h, coe_restrictScalars, span_eq]

theorem span_smul_eq (hu : span ℤ (Set.range u) = I.restrictScalars ℤ) (hv : span O (Set.range v) = X) :
    span ℤ (Set.range fun p : ι × κ => u p.1 • v p.2) = (I • X).restrictScalars ℤ := by
  refine le_antisymm (span_le.2 (Set.range_subset_iff.2 fun p => smul_mem_smul (I := I) (N := X)
    (hu.le (subset_span ⟨p.1, rfl⟩)) (hv.le (subset_span ⟨p.2, rfl⟩)))) fun x hx => ?_
  set P := span ℤ (Set.range fun p : ι × κ => u p.1 • v p.2)
  have generator (k) : I.restrictScalars ℤ ≤ P.comap ((LinearMap.toSpanSingleton A V (v k)).restrictScalars ℤ) :=
    hu.ge.trans (span_le.2 (Set.range_subset_iff.2 fun j => subset_span ⟨(j, k), rfl⟩))
  refine smul_induction_on (p := (· ∈ P)) (I := I) (N := X) hx (fun a ha y hy => ?_) fun _ _ => add_mem
  replace hy := hv.ge hy
  induction hy using span_induction generalizing a with
  | mem y hy => obtain ⟨k, rfl⟩ := hy; exact generator k ha
  | zero => simp
  | add y z _ _ hy hz => rw [smul_add]; exact add_mem (hy a ha) (hz a ha)
  | smul o y _ hy => rw [smul_comm, ← smul_assoc]; exact hy _ (I.smul_mem o ha)

/-- The group of a module, from generators of the group of the order. -/
theorem span_smul_eq_of_one (hu : span ℤ (Set.range u) = (1 : Submodule O A).restrictScalars ℤ)
    (hv : span O (Set.range v) = X) : span ℤ (Set.range fun p : ι × κ => u p.1 • v p.2) = X.restrictScalars ℤ :=
  (span_smul_eq hu hv).trans (congrArg _ (Submodule.one_smul _))

theorem span_mul_eq {J : Submodule O A} {w : κ → A} (hu : span ℤ (Set.range u) = I.restrictScalars ℤ)
    (hw : span ℤ (Set.range w) = J.restrictScalars ℤ) :
    span ℤ (Set.range fun p : ι × κ => u p.1 * w p.2) = (I * J).restrictScalars ℤ :=
  span_smul_eq (V := A) (I := I) (X := J) hu (span_eq_of_span_int hw)

theorem span_algebraMap_basis (b : Basis ι ℤ O) :
    span ℤ (Set.range fun j => algebraMap O A (b j)) = (1 : Submodule O A).restrictScalars ℤ := by
  rw [← Function.comp_def, Set.range_comp, ← Algebra.coe_linearMap, ← LinearMap.coe_restrictScalars ℤ, ← map_span,
    b.span_eq, Submodule.map_top, one_eq_range]
  rfl

theorem coeSubmodule_smul (𝔞 : Ideal O) : IsLocalization.coeSubmodule A 𝔞 • X = 𝔞 • X := by
  refine le_antisymm (smul_le.2 ?_) (smul_le.2 fun a ha x hx => ?_)
  · rintro _ ⟨a, ha, rfl⟩ x hx
    exact (algebraMap_smul A a x).symm ▸ smul_mem_smul ha hx
  · exact algebraMap_smul A a x ▸ smul_mem_smul (I := IsLocalization.coeSubmodule A 𝔞) ⟨a, ha, rfl⟩ hx

end Span

variable {Γ : Ctx}

/-- The action of `A` on `V` is computed in polynomial time. -/
@[expose] def PolySMul (Γ : Ctx) (A V : Γ.ι → Type) [∀ i, SMul (A i) (V i)] [∀ i, Enc (A i)] [∀ i, Enc (V i)] : Prop :=
  Poly (Γ.all fun i => A i × V i) fun p => p.2.1.1 • p.2.1.2

/-- A ring acts on itself. -/
theorem PolySMul.self {A : Γ.ι → Type} [∀ i, CommRing (A i)] [∀ i, Enc (A i)] [PRing A]
    (h1 : Known (Poly.var (Γ := Γ) (α := fun i => A i × A i) (P := ⊤)).fst.ring_one_of := by poly) : PolySMul Γ A A :=
  Poly.var.fst.ring_mul Poly.var.snd h1

namespace PolySMul

section
variable {A V : Γ.ι → Type} [∀ i, SMul (A i) (V i)] [∀ i, Enc (A i)] [∀ i, Enc (V i)] (act : PolySMul Γ A V)
include act

local_rules [le] PolySMul

theorem smul {a : ∀ i, A i} {x : ∀ i, V i} (ha : Poly Γ a) (hx : Poly Γ x) : Poly Γ fun i => a i • x i :=
  Poly.feed (f := fun _ (p : _ × _) => p.1 • p.2) act .refl (ha.mk hx) fun _ => trivial

variable {ι κ : Γ.ι → Type} [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)]
  [∀ i, Enumeration (κ i)] [∀ i, Enc (κ i)] [∀ i, Enc.Injective (κ i)] {u : ∀ i, ι i → A i} {v : ∀ i, κ i → V i}

private theorem product (hu : Poly Γ u) (hv : Poly Γ v) :
    Poly (Γ.all fun i => ι i × κ i) fun p => u p.1 p.2.1.1 • v p.1 p.2.1.2 := by poly [smul]

/-- The products of the members of two families. -/
theorem products (hu : Poly Γ u) (hv : Poly Γ v) : Poly Γ fun i (p : ι i × κ i) => u i p.1 • v i p.2 :=
  .lam (hu.enum_of_fun.prod hv.enum_of_fun) (act.product hu hv)

end

variable {O A V ι κ : Γ.ι → Type} [∀ i, CommRing (O i)] [∀ i, CommRing (A i)] [∀ i, Algebra (O i) (A i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module (A i) (V i)] [∀ i, Module (O i) (V i)] [∀ i, IsScalarTower (O i) (A i) (V i)]
  [∀ i, Module ℚ (V i)] [∀ i, QCoord (V i)] [∀ i, Enc (A i)] [∀ i, Enc (V i)] [PCoord V] [∀ i, Enumeration (ι i)]
  [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] [∀ i, Enumeration (κ i)] [∀ i, Enc (κ i)] [∀ i, Enc.Injective (κ i)]
  {I : ∀ i, Submodule (O i) (A i)} {X : ∀ i, Submodule (O i) (V i)} {u : ∀ i, ι i → A i} {v : ∀ i, κ i → V i}
  (act : PolySMul Γ A V) (h0 : Poly Γ fun i => (0 : V i)) (hu : Poly Γ u) (hv : Poly Γ v)
include act h0 hu hv

/-- The group of `I • X`, from generators `u` of the group of `I` and generators `v` of `X`. -/
theorem grp_smul (eu : ∀ i, span ℤ (Set.range (u i)) = (I i).restrictScalars ℤ)
    (ev : ∀ i, span (O i) (Set.range (v i)) = X i) : Poly Γ fun i => (I i • X i).restrictScalars ℤ :=
  (h0.zspan_range (act.products hu hv)).congr fun i => span_smul_eq (eu i) (ev i)

/-- The group of a span, from generators `u` of the group of the order. -/
theorem grp_span (eu : ∀ i, span ℤ (Set.range (u i)) = (1 : Submodule (O i) (A i)).restrictScalars ℤ) :
    Poly Γ fun i => (span (O i) (Set.range (v i))).restrictScalars ℤ :=
  (act.grp_smul h0 hu hv eu fun _ => rfl).congr fun _ => congrArg _ (Submodule.one_smul _)

end PolySMul

end QL
