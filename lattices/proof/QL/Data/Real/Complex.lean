/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Data.Real.Closure
public import QL.Data.Ring.GaussRat
import QL.Poly.Tactic.Reuse.Keep
import QL.Data.Ring.Sum
public import QL.Data.Real.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # Complex numbers that are approximated in polynomial time -/

public section

namespace QL

open Complex Finset
open scoped Real

/-- `f i` is approximated by elements of `ℚ(i)` in polynomial time. -/
@[expose] def PolyC (Γ : Ctx) (f : Γ.ι → ℂ) : Prop :=
  ∃ a : Γ.ι → ℕ → QI, Poly Γ.prec (fun p => a p.1 p.2.1.n) ∧ ∀ i l, ‖(a i l).toC - f i‖ ≤ 2⁻¹ ^ l

variable {Γ : Ctx} {f g : Γ.ι → ℂ}

namespace PolyC

local_rules PolyC

theorem of_re_im (h : PolyR Γ fun i => (f i).re) (h' : PolyR Γ fun i => (f i).im) : PolyC Γ f := by
  obtain ⟨a, ha, near_re⟩ := h.exists_approx
  obtain ⟨b, hb, near_im⟩ := h'.exists_approx
  refine ⟨fun i l => ⟨a i (l + 1), b i (l + 1)⟩, .qi_mk (ha.shift (.un_const 1) :) (hb.shift (.un_const 1) :),
    fun i l => ?_⟩
  calc _ ≤ |a i (l + 1) - (f i).re| + |b i (l + 1) - (f i).im| := (norm_le_abs_re_add_abs_im _).trans_eq (by simp)
    _ ≤ 2⁻¹ ^ (l + 1) + 2⁻¹ ^ (l + 1) := add_le_add (near_re ..) (near_im ..)
    _ = 2⁻¹ ^ l := by ring

theorem ofReal {x : Γ.ι → ℝ} (h : PolyR Γ x) : PolyC Γ fun i => x i := of_re_im h .zero

theorem zero : PolyC Γ fun _ => 0 := ofReal .zero

theorem one : PolyC Γ fun _ => 1 := ofReal .one

theorem I : PolyC Γ fun _ => I := of_re_im .zero .one

/-! ### Operations on one approximation of each argument -/

/-- One approximation, with `n` places. -/
private theorem approx (h : PolyC Γ f) {Δ : Ctx} {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) {n : Δ.ι → ℕ} (hn : PolyU Δ n) :
    ∃ z : Δ.ι → QI, Poly Δ z ∧ ∀ j, ‖(z j).toC - f (φ j)‖ ≤ 2⁻¹ ^ n j :=
  have ⟨a, ha, near⟩ := h
  ⟨fun j => a (φ j) (n j), ha.feed (f := fun i (u : UnaryNumber) => a i u.n) hφ hn fun _ => trivial, fun _ => near ..⟩

private theorem of_qi {z : Γ.prec.ι → QI} (hz : Poly Γ.prec z) (near : ∀ p, ‖(z p).toC - f p.1‖ ≤ 2⁻¹ ^ p.2.1.n) :
    PolyC Γ f := ⟨fun i l => z ⟨i, ⟨l⟩, trivial⟩, hz, fun i l => near ⟨i, ⟨l⟩, trivial⟩⟩

theorem conj (h : PolyC Γ f) : PolyC Γ fun i => starRingEnd ℂ (f i) :=
  have ⟨_, hz, near⟩ := h.approx Ctx.Le.refl.ext polyU_prec
  of_qi hz.qi_star fun p => by simpa only [QI.toC_star, ← map_sub, norm_conj] using near p

theorem add (h : PolyC Γ f) (h' : PolyC Γ g) : PolyC Γ fun i => f i + g i := by
  obtain ⟨z, hz, near⟩ := h.approx Ctx.Le.refl.ext polyU_prec.un_succ
  obtain ⟨w, hw, near'⟩ := h'.approx Ctx.Le.refl.ext polyU_prec.un_succ
  refine of_qi (z := fun p => z p + w p) (by poly) fun p => ?_
  rw [map_add, add_sub_add_comm]
  exact (norm_add_le_of_le (near p) (near' p)).trans_eq (by ring)

theorem neg (h : PolyC Γ f) : PolyC Γ fun i => -f i :=
  have ⟨z, hz, near⟩ := h.approx Ctx.Le.refl.ext polyU_prec
  of_qi (z := fun p => -z p) (by poly) fun p => by
    simpa only [map_neg, neg_sub_neg, norm_sub_rev] using near p

theorem ite {R : Γ.ι → Prop} [∀ i, Decidable (R i)] (hR : Poly Γ R) (h : PolyC (Γ.sub R) fun p => f p.1)
    (h' : PolyC (Γ.sub fun i => ¬R i) fun p => g p.1) : PolyC Γ fun i => if R i then f i else g i := by
  have inside {Q : Γ.ι → Prop} : (Γ.prec.sub fun p => Q p.1).Le (Γ.sub Q) fun p => ⟨p.1.1, p.2⟩ :=
    Ctx.Le.refl.ext.sub.toSub _
  obtain ⟨z, hz, near⟩ := h.approx inside polyU_prec.weakenSub
  obtain ⟨w, hw, near'⟩ := h'.approx inside polyU_prec.weakenSub
  refine of_qi (.dite (f := fun p e => z ⟨p, e⟩) (g := fun p e => w ⟨p, e⟩) hR.weaken hz hw) fun p => ?_
  split_ifs with e
  exacts [near ⟨p, e⟩, near' ⟨p, e⟩]

theorem ite' {R : Γ.ι → Prop} [∀ i, Decidable (R i)] (hR : Poly Γ R) (h : PolyC Γ f) (h' : PolyC Γ g) :
    PolyC Γ fun i => if R i then f i else g i := ite hR h.weakenSub h'.weakenSub

end PolyC

namespace PolyR

attribute [scoped poly] PolyC.ofReal PolyC.zero PolyC.one PolyC.I
  PolyC.conj PolyC.add PolyC.neg PolyC.ite

end PolyR

end QL
