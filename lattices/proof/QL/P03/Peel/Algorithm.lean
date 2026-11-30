/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P03.Peel.Peeling
public import QL.P03.Descent.Basic
import QL.Lattice.Reduce.Basis
import QL.Text.Alg.Value.Compute
import QL.Text.Alg.Course.Plain
public import QL.Text.Alg.Value.Output
public import QLStatement.P03.Lemmas.Peel.Close
import QL.Num.Logs.Basic
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.DedekindDomain.Basic
import QL.Lattice.Euclid.Flag.Blocks
public import QL.Lattice.Euclid.Dual.Duality
public import QL.Lattice.Euclid.Sub.Primitive

/-! # Paper 3, Section 17.2: the algorithm Peel

ONE text serves the algorithm as printed (`Desk.ideal`: real numbers, any lattice) and the rules of Appendix B.3
(`Desk.rat`): it is generic in the data `V` for vectors and `K` for numbers. -/

public section

namespace QL.P03

open InnerProductSpace (gramSchmidt)
open Euclid Real Submodule
open scoped ENNReal

variable {F V K : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {n k : ℕ} {S : Interface}

/-! ## Parameters -/

/-- P03, Convention 17.7: `c₀ < 2.33`. -/
theorem cZero_lt : cZero < 2.33 := by
  unfold cZero
  interval

theorem one_le_cZero : 1 ≤ cZero := by logs [cZero]

theorem omega_sq (nb : ℕ) : omega nb ^ 2 = log (2 * nb + 4 : ℕ) / π := by
  rw [omega, sq_sqrt (div_nonneg (log_nonneg (by linarith [nb.cast_nonneg (α := ℝ)])) pi_pos.le)]
  norm_cast

@[sign] theorem omega_pos (nb : ℕ) : 0 < omega nb :=
  sqrt_pos.2 (div_pos (log_pos (by linarith [nb.cast_nonneg (α := ℝ)])) pi_pos)

theorem sixteen_le_rstar (nb : ℕ) : 16 ≤ rstar nb := Nat.le_add_left ..

namespace PeelPar

variable {P : PeelPar n} (hP : P.Valid)
include hP

/-- «`r_* ≥ 40`» (proof of Theorem 18.6; that of Lemma 17.12 has `r_* - 1 ≥ 39`) -/
theorem Valid.forty_le : 40 ≤ rstar P.nb := by
  have rank : 16 ≤ P.nb := (sixteen_le_rstar _).trans (hP.rstar_le.trans (hP.lt.le.trans hP.le))
  have root : 4 ≤ ⌈√(P.nb : ℝ)⌉₊ := by logs
  have five_lg : 20 ≤ ⌈5 * logb 2 P.nb⌉₊ := by logs
  unfold rstar
  omega

theorem Valid.ranks : 40 ≤ rstar P.nb ∧ rstar P.nb ≤ P.r₁ ∧ P.r₁ < n ∧ n ≤ P.nb :=
  ⟨hP.forty_le, hP.rstar_le, hP.lt, hP.le⟩

theorem Valid.one_le_omega : 1 ≤ omega P.nb := by
  rw [omega, one_le_sqrt, one_le_div pi_pos]
  logs [show 40 ≤ P.nb by have := hP.ranks; omega]

end PeelPar

@[sign] theorem epsB_pos (n : ℕ) : 0 < epsB n := by unfold epsB; positivity

/-- The tolerances of Appendix B.3; `ε = η = 0` and `γ = P.γ` is the idealized algorithm. -/
structure Tol (P : PeelPar n) (ε η γ : ℝ) : Prop where
  eps : ε ∈ Set.Icc 0 (epsB n)
  eta : η ∈ Set.Icc 0 (2⁻¹ ^ (5 * n) : ℝ)
  gamma : γ ≤ exp ε * P.γ

theorem Tol.ideal (P : PeelPar n) : Tol P 0 0 P.γ := ⟨⟨le_rfl, (epsB_pos n).le⟩, ⟨le_rfl, by positivity⟩, by simp⟩

theorem Tol.rules (P : PeelPar n) : Tol P (epsB n) (2⁻¹ ^ (5 * n)) (exp (epsB n) * P.γ) :=
  ⟨⟨(epsB_pos n).le, le_rfl⟩, ⟨by positivity, le_rfl⟩, le_rfl⟩

/-- «`r_*² ≥ nb`» (proof of Theorem 18.6; that of Lemma 17.10 has `n ≤ r_*²`) -/
theorem le_rstar_sq (nb : ℕ) : nb ≤ rstar nb ^ 2 := by
  have root : √nb ≤ rstar nb := by logs [rstar]
  logs

/-! ## Normalized log-profiles -/

/-- PAPER. P03 (17.1): the convex function `x ↦ max {x - t, 0}` lies below its chord on `[t₋, t₊]`. -/
theorem areaBar_le {ι : Type} [Fintype ι] {p : ι → ℝ} {lo hi t : ℝ} (h : ∀ i, lo ≤ p i ∧ p i ≤ hi) (lt : lo < hi)
    (ht : lo ≤ t ∧ t ≤ hi) : areaBar p t ≤ (hi - t) / (hi - lo) * ∑ i, (p i - lo) := by
  have length : 0 < hi - lo := sub_pos.2 lt
  have convex : ConvexOn ℝ Set.univ fun x : ℝ => max (x - t) 0 :=
    ((convexOn_id convex_univ).sub (concaveOn_const t convex_univ)).sup (convexOn_const 0 convex_univ)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have chord := convex.2 (Set.mem_univ lo) (Set.mem_univ hi) (div_nonneg (sub_nonneg.2 (h i).2) length.le)
    (div_nonneg (sub_nonneg.2 (h i).1) length.le) (by field_simp; ring)
  have point : (hi - p i) / (hi - lo) * lo + (p i - lo) / (hi - lo) * hi = p i := by field_simp; ring
  simp only [smul_eq_mul, point, max_eq_right (sub_nonpos.2 ht.1), max_eq_left (sub_nonneg.2 ht.2)] at chord
  exact chord.trans_eq (by ring)

/-- PAPER. P03 Definition 17.8: `Ā(t) = A_B(t + lg nd(X))`. -/
theorem areaBar_normProfile {b : Fin k → F} (hb : LinearIndependent ℝ b) (t : ℝ) :
    areaBar (normProfile b) t = area b (t + logb 2 (normalizedDet (spannedLattice b))) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [normProfile, logb_div (norm_ne_zero_iff.2 (InnerProductSpace.gramSchmidt_ne_zero i hb))
    (isBasis_spannedLattice hb).isLat.nd_pos.ne', sub_sub, add_comm]
  rfl

section
variable {P : PeelPar n} {X : Submodule ℤ F} {h : Hist F} {t η : ℝ} (hX : IsDiscreteLattice X)
  (hn : latticeRank X = n) (hh : Defined X h)
include hX hn hh

theorem Defined.rk_side (ς) : latticeRank (side (block X h) ς) = n - h.length := by
  obtain ⟨h₁, h₂, -⟩ := hh.block_spec hX
  rw [P03.rk_side h₁]
  omega

theorem strategy_p : (P.strategy t η (covolume X)).p h =
    if P.r₁ < n - h.length then 0 else min 1 (2 ^ n * max (t - P.w' - relU X (block X h) - η) 0) := by
  rw [relU, normalizedDet, normalizedDet, hn, (hh.block_spec hX).2.2.2,
    show latticeRank (block X h) = _ from hh.rk_side hX hn true]
  rfl

theorem strategy_s (ς) : (P.strategy t η (covolume X)).s h ς =
    (if P.r₁ < n - h.length then 2 ^ t * normalizedDet X else 2 ^ P.w * normalizedDet (side (block X h) ς)) /
      √(n - h.length : ℕ) := by
  obtain ⟨h₁, -, -, h₂⟩ := hh.block_spec hX
  rw [normalizedDet, normalizedDet, hn, hh.rk_side hX hn, covol_side h₁, h₂]
  rfl

end

/-! ## The chain `X₁ ⊆ X₂` of a block -/

section

variable {X : Submodule ℤ F} {h : Hist F} {x : F}

theorem inner_projAlong {L : Submodule ℤ F} (hx : x ∈ (linearSpan L)ᗮ) (v : F) :
    inner ℝ x (projAlong L v) = inner ℝ x v := by
  rw [eq_comm, ← sub_eq_zero, ← inner_sub_right]
  exact inner_left_of_mem_orthogonal (sub_projAlong_mem _ v) hx

/-- The block is `X₂/X₁`. -/
theorem Defined.chain : ∀ {h : Hist F}, Defined X h →
    IsSaturated (blockBot X h) (blockTop X h) ∧ block X h = quotientLattice (blockBot X h) (blockTop X h)
  | [], _ => ⟨isSaturated_bot X, by simp [block, blockBot, blockTop]⟩
  | (true, x) :: h, ⟨hh, hx⟩ => by
    obtain ⟨sat, e⟩ := chain hh
    replace hx : IsPrim (quotientLattice (blockBot X h) (blockTop X h)) x := e ▸ hx
    exact ⟨hx.2.preim, (congrArg (quotientLattice _) e).trans (along_preim_left sat.le hx.2.le).symm⟩
  | (false, y) :: h, ⟨hh, hy⟩ => by
    obtain ⟨sat, e⟩ := chain hh
    have top : preim _ _ (hyper _ y) = hyper (blockTop X h) y := preim_hyper (e ▸ hy.mem :)
    refine ⟨sat.of_le (top ▸ le_preim sat.le _ :) inf_le_left, ?_⟩
    change hyper (block X h) y = quotientLattice (blockBot X h) (hyper _ y)
    rw [← top, along_preim (isSat_hyper ..).le, e]

omit [FiniteDimensional ℝ F] in
theorem isSat_blockTop (X : Submodule ℤ F) : ∀ h : Hist F, IsSaturated (blockTop X h) X
  | [] => isSaturated_self X
  | (true, _) :: h => isSat_blockTop X h
  | (false, y) :: h => (isSat_hyper _ y).trans (isSat_blockTop X h)

/-- PAPER. P03, after Algorithm 17.9: each block is `M = X₂/X₁` for primitive sublattices `X₁ ⊆ X₂` of `X`. -/
theorem Defined.block_eq_along (hh : Defined X h) : IsSaturated (blockBot X h) X ∧ IsSaturated (blockTop X h) X ∧
    blockBot X h ≤ blockTop X h ∧ block X h = quotientLattice (blockBot X h) (blockTop X h) :=
  ⟨hh.chain.1.trans (isSat_blockTop X h), isSat_blockTop X h, hh.chain.1.le, hh.chain.2⟩

private theorem Defined.rk_blockTop (hX : IsDiscreteLattice X) (hh : Defined X h) :
    latticeRank (blockTop X h) + h.length = latticeRank (blockBot X h) + latticeRank X := by
  have quotient := hh.chain.1.rk_along_add (hX.mono (isSat_blockTop X h).le)
  have rank := (hh.block_spec hX).2.1
  rw [← hh.chain.2] at quotient
  omega

/-- PAPER. P03 Section 17.2: an iteration of step 1 or a primal step enlarges `X₁`, by one in the rank. -/
theorem Defined.chain_primal (hX : IsDiscreteLattice X) (hh : Defined X ((true, x) :: h)) :
    blockTop X ((true, x) :: h) = blockTop X h ∧ blockBot X h < blockBot X ((true, x) :: h) ∧
      latticeRank (blockBot X ((true, x) :: h)) = latticeRank (blockBot X h) + 1 := by
  have before := Defined.rk_blockTop hX hh.1
  have after : latticeRank (blockTop X h) + (h.length + 1) = _ := hh.rk_blockTop hX
  have rank : latticeRank (blockBot X ((true, x) :: h)) = latticeRank (blockBot X h) + 1 := by omega
  refine ⟨rfl, lt_of_le_of_ne (le_preim (Defined.chain hh.1).1.le _) fun same => ?_, rank⟩
  rw [← same] at rank
  omega

/-- PAPER. P03 Section 17.2: a dual step replaces `X₂` by a primitive sublattice of corank one. -/
theorem Defined.chain_dual (hX : IsDiscreteLattice X) (hh : Defined X ((false, x) :: h)) :
    blockBot X ((false, x) :: h) = blockBot X h ∧ IsSaturated (blockTop X ((false, x) :: h)) (blockTop X h) ∧
      latticeRank (blockTop X ((false, x) :: h)) + 1 = latticeRank (blockTop X h) := by
  have before := Defined.rk_blockTop hX hh.1
  have after : _ + (h.length + 1) = latticeRank (blockBot X h) + _ := hh.rk_blockTop hX
  exact ⟨rfl, isSat_hyper .., by omega⟩

omit [FiniteDimensional ℝ F] in
/-- In step 1 the block is a quotient of `X`. -/
theorem blockTop_eq : ∀ {h : Hist F}, (∀ p ∈ h, p.1 = true) → blockTop X h = X
  | [], _ => rfl
  | _ :: _, pos => by rw [blockTop, pos _ (.head _), Bool.cond_true, blockTop_eq fun p hp => pos p (.tail _ hp)]

@[simp] theorem Hist.turn_true {V : Type} (h : Hist V) : h.turn true = h := by simp [turn]

/-- The dual of a block of `X` is a block of `X^*`. -/
theorem Defined.turn (hX : IsDiscreteLattice X) : ∀ {h}, Defined X h → ∀ ς,
    Defined (side X ς) (h.turn ς) ∧ block (side X ς) (h.turn ς) = side (block X h) ς
  | _, hh, true => by simpa [side] using hh
  | [], _, false => ⟨trivial, rfl⟩
  | (ς, x) :: h, ⟨hh, hx⟩, false => by
    obtain ⟨defined, block_eq⟩ := turn hX hh false
    have hM : IsDiscreteLattice (block X h) := (Defined.block_spec hX hh).1
    change (_ ∧ IsPrim (side (block _ (Hist.turn h false)) (ς == false)) x) ∧
      peelOff (block _ (Hist.turn h false)) (ς == false) x = dual (peelOff _ ς x)
    rw [block_eq]
    cases ς
    · refine ⟨⟨defined, hx⟩, ?_⟩
      rw [peelOff_false hM hx]
      exact (hx.2.isLat_along hM.isLat_dual).dual_dual.symm
    · have prim : IsPrim (dual (dual (block X h))) x := hM.dual_dual.symm ▸ hx
      refine ⟨⟨defined, prim⟩, (peelOff_false hM.isLat_dual prim).trans ?_⟩
      rw [hM.dual_dual]

/-- The list `l` is a basis of `M`, with the Gram-Schmidt norms `g`. -/
private def Bas (l : List F) (M : Submodule ℤ F) (g : List ℝ) : Prop :=
  ∃ (k : ℕ) (b : Fin k → F), List.ofFn b = l ∧ IsBasis b M ∧ List.ofFn (fun i => ‖gramSchmidt ℝ b i‖) = g

variable {X₁ : Submodule ℤ F} {l l' : List F} {g g' : List ℝ}

private theorem Bas.append (hs : IsSaturated X₁ X) (h : Bas l X₁ g) (mem : ∀ v ∈ l', v ∈ X)
    (h' : Bas (l'.map (projAlong X₁)) (quotientLattice X₁ X) g') : Bas (l ++ l') X (g ++ g') := by
  obtain ⟨k, b, rfl, hb, rfl⟩ := h
  obtain ⟨m, c, rfl⟩ : ∃ (m : ℕ) (c : Fin m → F), List.ofFn c = l' := ⟨_, _, List.ofFn_get l'⟩
  obtain ⟨m', c', e, hc, rfl⟩ := h'
  rw [List.map_ofFn, List.ofFn_inj'] at e
  cases e
  obtain ⟨basis, gs_left, gs_right⟩ := hb.append hs (fun i => mem _ (List.mem_ofFn.2 ⟨i, rfl⟩)) hc
  refine ⟨_, _, List.ofFn_fin_append .., basis, ?_⟩
  rw [← List.ofFn_fin_append]
  congr 1
  funext i
  induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right, gs_left, gs_right]
  rfl

omit [FiniteDimensional ℝ F] in
private theorem Bas.single (hx : x ≠ 0) : Bas [x] (span ℤ {x}) [‖x‖] :=
  ⟨1, ![x], rfl, isBasis_single hx, by simp [gs_single]⟩

/-- PAPER. P03, after Algorithm 17.9: by (1.1) the lattice `M/(M ∩ y^⊥) = (ℤ y)^*` is generated by a vector of norm
`1/‖y‖`. -/
theorem along_hyper_eq (hX : IsDiscreteLattice X) (hx : IsPrim (dual X) x) :
    quotientLattice (hyper X x) X = dual (span ℤ {x}) ∧
    dual (span ℤ {x}) = span ℤ {(‖x‖ ^ 2)⁻¹ • x} ∧ ‖(‖x‖ ^ 2)⁻¹ • x‖ = 1 / ‖x‖ := by
  refine ⟨by rw [← hx.dual_along_hyper hX, ((isSat_hyper X x).isLat_along hX).dual_dual], ?_, ?_⟩
  · rw [← (isBasis_single hx.1).dual.spannedLattice_eq, spannedLattice, Set.range_unique]
    exact congrArg (span ℤ {·}) ((dualFamily_last (k := 0) (isBasis_single hx.1).indep).trans
      (by rw [show Fin.last 0 = 0 from rfl, gs_single]))
  · rw [norm_smul, norm_inv, norm_pow, norm_norm]
    field_simp

/-- A lift of this generator extends a basis of `M ∩ y^⊥` to a basis of `M`. -/
private theorem dual_step (hX : IsDiscreteLattice X) (hx : IsPrim (dual X) x) {v : F} (hv : v ∈ X)
    (one : inner ℝ x v = 1) (h : Bas l (hyper X x) g) : Bas (l ++ [v]) X (g ++ [‖x‖⁻¹]) := by
  obtain ⟨quot, line, norm_eq⟩ := along_hyper_eq hX hx
  have spans : linearSpan (hyper X x) = linearSpan X ⊓ (span ℝ {x})ᗮ :=
    (Defined.block_spec (h := [(false, x)]) hX ⟨trivial, hx⟩).2.2.1
  have proj : projAlong (hyper X x) v = (span ℝ {x}).starProjection v := by
    have on_line := starProjection_apply_mem (span ℝ {x}) v
    refine eq_starProjection_of_mem_orthogonal ?_ (le_orthogonal_orthogonal _ ?_) <;> rw [show span ℝ _ = _ from spans]
    · exact orthogonal_le inf_le_right (le_orthogonal_orthogonal _ on_line)
    · exact ⟨sub_mem (subset_span hv) ((span_singleton_le_iff_mem ..).2 (mem_dual.1 hx.mem).1 on_line),
        sub_starProjection_mem_orthogonal v⟩
  refine h.append (isSat_hyper X x) (by simpa) ?_
  rw [List.map_singleton, proj, starProjection_singleton, one, quot, line, ← one_div ‖x‖, ← norm_eq, one_div]
  exact Bas.single (smul_ne_zero (inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 hx.1))) hx.1)

end

/-! ## Vectors of blocks are represented by lifts -/

@[simp] theorem Hist.length_vectors (φ : V → F) : ∀ h : Hist V, (h.vectors φ).length = h.length
  | [] => rfl
  | _ :: h => congrArg (· + 1) (length_vectors φ h)

theorem Hist.forall_sign_vectors {φ : V → F} : ∀ {h : Hist V}, (∀ p ∈ h, p.1 = true) → ∀ p ∈ h.vectors φ, p.1 = true
  | [], _ => nofun
  | _ :: _, pos => List.forall_mem_cons.2 ((List.forall_mem_cons.1 pos).imp_right forall_sign_vectors)

/-- The members of `h` are lifts of primitive vectors. -/
@[expose] def Held (φ : V → F) (X : Submodule ℤ F) : Hist V → Prop :=
  Hist.All fun h ς u => φ u ∈ h.top φ X ς ∧ IsPrim (side (block X (h.vectors φ)) ς) (h.drawn φ ς u)

section
variable {φ : V → F} {X : Submodule ℤ F} {h : Hist V}

theorem Held.defined : ∀ {h : Hist V}, Held φ X h → Defined X (h.vectors φ)
  | [], _ => trivial
  | _ :: _, hh => ⟨defined hh.1, hh.2.2⟩

theorem ofFn_comp_get {α : Type} (φ : V → α) (C : List V) : List.ofFn (φ ∘ C.get) = C.map φ :=
  List.ofFn_getElem_eq_map ..

omit [FiniteDimensional ℝ F] in
private theorem Bas.isBasis {C : List V} {M : Submodule ℤ F} {g} (h : Bas (C.map φ) M g) :
    IsBasis (φ ∘ C.get) M ∧ List.ofFn (fun i => ‖gramSchmidt ℝ (φ ∘ C.get) i‖) = g := by
  obtain ⟨k, b, e, hb, e'⟩ := h
  rw [← ofFn_comp_get, List.ofFn_inj'] at e
  cases e
  exact ⟨hb, e'⟩

omit [FiniteDimensional ℝ F] in
theorem mem_orthogonal_lat {C : List V} {v : F} :
    v ∈ (linearSpan (spannedLattice (φ ∘ C.get)))ᗮ ↔ ∀ u ∈ C, inner ℝ (φ u) v = 0 := by
  rw [spannedLattice, linearSpan, span_span_of_tower, ← span_singleton_le_iff_mem, ← isOrtho_iff_le, isOrtho_comm,
    isOrtho_span]
  simp [List.forall_mem_iff_get]

/-- `X₂` is orthogonal to the lifts with the other sign. -/
theorem Hist.top_eq (h : Hist V) (ς) :
    h.top φ X ς = side X ς ⊓ (linearSpan (spannedLattice (φ ∘ (h.held (!ς)).get)))ᗮ.restrictScalars ℤ := by
  ext v
  rw [mem_inf, restrictScalars_mem, mem_orthogonal_lat]
  induction h with
  | nil => simp [top, turn, vectors, blockTop, held]
  | cons p h ih =>
    obtain same | other := Bool.eq_or_eq_not p.1 ς
    · simpa [top, turn, vectors, blockTop, held, same] using ih
    have pairing (orth : ∀ u ∈ held h (!ς), inner ℝ (φ u) v = 0) :
        inner ℝ (drawn φ h (!ς) p.2) v = inner ℝ (φ p.2) v := by
      rw [real_inner_comm, real_inner_comm v]
      exact inner_projAlong (mem_orthogonal_lat.2 orth) _
    have held_cons : held (p :: h) (!ς) = held h (!ς) ++ [p.2] := by simp [held, other]
    have top_cons : top φ X (p :: h) ς = hyper (top φ X h ς) (drawn φ h (!ς) p.2) := by
      simp [top, turn, vectors, blockTop, other]
    rw [top_cons, held_cons, mem_hyper, ih, List.forall_mem_append, List.forall_mem_singleton, and_assoc]
    exact and_congr_right' (and_congr_right fun orth => by rw [pairing orth])

variable (hX : IsDiscreteLattice X)
include hX

/-- The lifts «form a basis of the sublattice by which the quotient is taken». -/
theorem Held.isBasis_held (ς) : ∀ {h : Hist V}, Held φ X h →
    IsBasis (φ ∘ (h.held ς).get) (blockBot (side X ς) ((h.vectors φ).turn ς))
  | [], _ => ⟨linearIndependent_empty_type (ι := Fin 0), by simp [spannedLattice, blockBot, Hist.turn, Hist.vectors,
    Hist.held]⟩
  | (ς', u) :: h, ⟨hh, mem, prim⟩ => by
    replace hh : Held φ X h := hh
    have ih := hh.isBasis_held ς
    by_cases same : ς' = ς
    swap
    · have held : Hist.held ((ς', u) :: h) ς = Hist.held h ς := by simp [Hist.held, same]
      rw [held]
      simpa [Hist.vectors, Hist.turn, blockBot, beq_false_of_ne same] using ih
    subst same
    obtain ⟨defined, block_eq⟩ := hh.defined.turn hX ς'
    obtain ⟨sat, e⟩ := defined.chain
    rw [← block_eq, e, Hist.drawn, ih.spannedLattice_eq] at prim
    have step := Bas.append (sat.of_le (le_preim sat.le _) inf_le_left)
      ⟨_, _, ofFn_comp_get .., ih, rfl⟩ (l' := [φ u])
      (List.forall_mem_singleton.2 (mem_preim.2 ⟨mem, mem_span_singleton_self _⟩))
      ((along_preim prim.2.le).symm ▸ Bas.single prim.1)
    have held : Hist.held ((ς', u) :: h) ς' = Hist.held h ς' ++ [u] := by simp [Hist.held]
    rw [← List.map_singleton, ← List.map_append, ← held] at step
    simpa [Hist.vectors, Hist.turn, blockBot, Hist.drawn, ih.spannedLattice_eq] using step.isBasis.1

/-- `M^ς = X₂/X₁`, where `X₁` is generated by the lifts with the sign `ς`. -/
theorem Held.chain (hh : Held φ X h) (ς) : IsSaturated (spannedLattice (φ ∘ (h.held ς).get)) (h.top φ X ς) ∧
    side (block X (h.vectors φ)) ς = quotientLattice (spannedLattice (φ ∘ (h.held ς).get)) (h.top φ X ς) := by
  obtain ⟨defined, block_eq⟩ := hh.defined.turn hX ς
  rw [(hh.isBasis_held hX ς).spannedLattice_eq, ← block_eq]
  exact defined.chain

end

/-! ## The text -/

/-- The Gram-Schmidt norms of the output, if those of the last block are `g`. -/
@[expose] noncomputable def outNorms (h : Hist F) (g : List ℝ) : List ℝ :=
  ((h.filter (·.1)).map (‖·.2‖)).reverse ++ g ++ (h.filter (!·.1)).map (‖·.2‖⁻¹)

namespace Desk

variable (d : Desk F V K) (u : Subs S V K) (P : PeelPar n)

/-- The squared bound of step 3 after the history `h`. -/
abbrev lastAt (h : Hist V) : K := d.last h (d.side h true)

/-- The sign: `+` in step 1, random in step 2. -/
@[expose]
noncomputable def sign (h : Hist V) : Alg S Bool := if P.r₁ < n - h.length then pure true else u.flip (d.probAt h)

/-- What follows the sign, in step 1 or 2. -/
@[expose] noncomputable def afterSign [Enc V] (h : Hist V) (ς : Bool) : Alg S (Hist V ⊕ Option (Hist V)) :=
  (d.basis u P h ς).bind fun o => o.elim (pure (.inr none)) (d.drawStep u h ς · (d.widthAt P h ς))

/-- The lift that is kept. -/
@[expose] noncomputable def rep (h : Hist V) (ς : Bool) (x : V) : V :=
  have : Nonempty V := ⟨x⟩
  (d.shorten h ς (d.lift h ς x)).val

/-- The output of step 4. -/
@[expose] noncomputable def lifts (h : Hist V) (C : List V) : List V := (d.reduce (d.ordered h C)).val

/-- The computations on vectors are correct for the lattice `X` of rank `n` and a basis `B` with `‖B̃‖ ≤ g`. -/
structure Sound (n : ℕ) (X : Submodule ℤ F) (g : ℝ) : Prop where
  isLat : IsDiscreteLattice X
  rk : latticeRank X = n
  inj : d.φ.Injective
  surj : ∀ C, ∀ x ∈ spannedLattice (d.fam C), ∃ v, d.φ v = x
  ends : ∀ h : Hist V, ∃ C, (d.quot h).Out ⊤ C
  quot : ∀ h : Hist V, Held d.φ X h → (∀ p ∈ h, p.1 = true) →
    (d.quot h).Sure ⊤ fun C => IsBasis (d.fam C) (block X (d.hist h)) ∧ maxGramSchmidtNorm (d.fam C) ≤ g
  side : ∀ (h : Hist V) ς, Held d.φ X h → IsBasis (d.fam (d.side h ς)) (P03.side (block X (d.hist h)) ς)
  ofFull : ∀ C v, LinearIndependent ℝ (d.fam C) → IsFull (spannedLattice (d.fam C)) (d.fam v) →
    IsBasis (d.fam (d.ofFull C v)) (spannedLattice (d.fam C)) ∧ maxGramSchmidtNorm (d.fam (d.ofFull C v)) ≤
      maxGramSchmidtNorm (d.fam v)
  lift : ∀ (h : Hist V) ς x, Held d.φ X h → d.φ x ∈ P03.side (block X (d.hist h)) ς →
    d.φ (d.lift h ς x) ∈ h.top d.φ X ς ∧ h.drawn d.φ ς (d.lift h ς x) = d.φ x
  shorten : ∀ (h : Hist V) ς v, ∃ v', (d.shorten h ς v).Out ⊤ v' ∧ (Held d.φ X h → d.φ v ∈ h.top d.φ X ς →
    d.φ v' ∈ h.top d.φ X ς ∧ h.drawn d.φ ς v' = h.drawn d.φ ς v)
  gen : ∀ (h : Hist V) y, Held d.φ X h → (∃ v ∈ h.top d.φ X true, inner ℝ (h.drawn d.φ false y) v = 1) →
    d.φ (d.gen h y) ∈ h.top d.φ X true ∧ inner ℝ (h.drawn d.φ false y) (d.φ (d.gen h y)) = 1
  reduce : ∀ A, ∃ A', (d.reduce A).Out ⊤ A' ∧ (IsBasis (d.fam A) X → IsBasis (d.fam A') X ∧
    List.ofFn (fun i => ‖gramSchmidt ℝ (d.fam A') i‖) = List.ofFn fun i => ‖gramSchmidt ℝ (d.fam A) i‖)

/-- The rules of Appendix B.3: factors in `[e^(-ε), e^ε]`, conditions become stronger, widths are rounded down,
`U₀ - U` is lowered by at most `η`. -/
structure Near (t ε η : ℝ) (X : Submodule ℤ F) : Prop where
  om2 : d.val d.om2 ∈ Set.Icc (omega P.nb ^ 2) ((exp ε * omega P.nb) ^ 2)
  width : ∀ (h : Hist V) ς, Held d.φ X h → h.length < n → d.val (d.widthAt P h ς) ∈
    Set.Icc ((exp (-ε) * (P.strategy t 0 (covolume X)).s (d.hist h) ς) ^ 2)
      ((P.strategy t 0 (covolume X)).s (d.hist h) ς ^ 2)
  prob : ∀ h : Hist V, Held d.φ X h → h.length < n → d.p P h ∈
    Set.Icc ((P.strategy t η (covolume X)).p (d.hist h)) ((P.strategy t 0 (covolume X)).p (d.hist h))
  last : ∀ h : Hist V, Held d.φ X h → h.length < n → d.val (d.lastAt h) ∈
    Set.Icc ((exp (-ε) * (2 ^ P.w * normalizedDet (block X (d.hist h)))) ^ 2)
      ((2 ^ P.w * normalizedDet (block X (d.hist h))) ^ 2)

theorem Sound.mono {d : Desk F V K} {X g g'} (hd : d.Sound n X g) (le : g ≤ g') : d.Sound n X g' :=
  { hd with quot := fun h hh pos => (hd.quot h hh pos).mono fun _ => .imp_right (·.trans le) }

/-- P03, after Convention 17.7: the Gram-Schmidt norms of the basis computed with `𝒜` are at most `γ λ_r(Λ)` if the
output solves SIVP within `γ`. -/
theorem Sound.ofFull_of_isSivp {d : Desk F V K} {X g γ C v} (hd : d.Sound n X g) (hC : LinearIndependent ℝ (d.fam C))
    (o : IsSivp d.φ γ C (some v)) : IsBasis (d.fam (d.ofFull C v)) (spannedLattice (d.fam C)) ∧
      maxGramSchmidtNorm (d.fam (d.ofFull C v)) ≤ γ * successiveMinimum (spannedLattice (d.fam C)) C.length := by
  obtain ⟨_, ⟨⟩, full, short⟩ := o
  refine (hd.ofFull C v hC full).imp_right
    (·.trans (maxGramSchmidtNorm_le_of_norm_le ?_ fun i => short _ (List.getElem_mem i.2)))
  obtain _ | ⟨x, v⟩ := v
  · have rank : 0 = C.length := full.card.trans (isBasis_spannedLattice hC).latticeRank_eq
    exact (mul_eq_zero_of_right γ ((congrArg (successiveMinimum _) rank).symm.trans (lam_zero _))).ge
  · exact (norm_nonneg _).trans (short x List.mem_cons_self)

theorem near_ideal {d : Desk F V ℝ} {P : PeelPar n} {t : ℝ} {X} (e : d.toRules = .ideal P t X d.φ)
    (hX : IsDiscreteLattice X) (hn : latticeRank X = n)
    (side : ∀ (h : Hist V) ς, Held d.φ X h → IsBasis (d.fam (d.side h ς)) (P03.side (block X (d.hist h)) ς)) :
    d.Near P t 0 0 X := by
  refine ⟨?_, fun h ς hh _ => ?_, fun h hh _ => ?_, fun h hh _ => ?_⟩
  · simp [e, Rules.ideal]
  · rw [strategy_s hX hn hh.defined, ← (side h ς hh).spannedLattice_eq, Hist.length_vectors]
    by_cases first : P.r₁ < n - h.length <;> simp [widthAt, e, Rules.ideal, first]
  · rw [strategy_p hX hn hh.defined, show block X _ = _ from (side h true hh).spannedLattice_eq.symm,
      Hist.length_vectors]
    by_cases first : P.r₁ < n - h.length <;> simp [p, probAt, e, Rules.ideal, first]
  · rw [show block X _ = _ from (side h true hh).spannedLattice_eq.symm]
    simp [lastAt, e, Rules.ideal]

theorem Sound.near_ideal {d : Desk F V ℝ} {P : PeelPar n} {t g : ℝ} {X} (hd : d.Sound n X g)
    (e : d.toRules = .ideal P t X d.φ) : d.Near P t 0 0 X := Desk.near_ideal e hd.isLat hd.rk hd.side

end Desk

/-- What is assumed of the subroutines: samples within `η` in ranks up to `nb`; exact signs; `𝒜` solves SIVP within `γ`
in the ranks `r ≤ r₁`, except with probability `2^(-r)`, and its runs are independent. -/
structure Subs.Good (u : Subs S V K) (d : Desk F V K) (P : PeelPar n) (L : Laws S) (γ η : ℝ) : Prop where
  draw : ∀ C s, LinearIndependent ℝ (d.fam C) → C ≠ [] → C.length ≤ P.nb →
    omega P.nb ^ 2 * maxGramSchmidtNorm (d.fam C) ^ 2 ≤ d.val s →
      ∃ ν, (u.draw C s).Dist L ν ∧ (ν.map d.φ).totalVariation (cosetLaw (spannedLattice (d.fam C)) √(d.val s) 0) ≤ η
  flip : ∀ h, (u.flip (d.probAt h)).Dist L (sign (d.val (d.probAt h)))
  sivp : ∀ C, LinearIndependent ℝ (d.fam C) → C ≠ [] → C.length ≤ P.r₁ →
    (∃ μ, (u.sivp C).Dist L μ) ∧ (u.sivp C).prob L (¬IsSivp d.φ γ C ·) ≤ 2⁻¹ ^ C.length

/-! ## What holds of every run -/

namespace Desk

variable {d : Desk F V K} {u : Subs S V K} {P : PeelPar n} {X M : Submodule ℤ F} {g : ℝ} {h h' : Hist V}
  {C C' : List V} {ς : Bool} {x : V} {ans : AllowedAnswers S}

/-- The chain of sublattices, as in Fact 1.1 (f); `C` lists lifts of a basis of the block. -/
private theorem Sound.bas_lifts (hd : d.Sound n X g) : ∀ {h : Hist V} {C : List V} {l}, Held d.φ X h →
    (∀ c ∈ C, d.φ c ∈ h.top d.φ X true) → Bas (C.map (h.drawn d.φ true)) (block X (d.hist h)) l →
      Bas ((h.held true ++ C ++ d.rear h).map d.φ) X (outNorms (d.hist h) l)
  | [], C, l, _, _, hC => by
    have drawn : Hist.drawn d.φ [] true = d.φ := funext fun v => by
      rw [Hist.drawn, (Held.isBasis_held hd.isLat true (h := []) trivial).spannedLattice_eq]
      exact projAlong_bot _
    simpa [rear, outNorms, Hist.held, Hist.vectors, block, drawn, List.filterMap] using hC
  | (true, v) :: h, C, l, hh, mem, hC => by
    obtain ⟨sat, e⟩ := Held.chain hd.isLat hh.1 true
    have prim : IsPrim (block X (d.hist h)) (Hist.drawn d.φ h true v) := hh.2.2
    have bot : spannedLattice (d.fam (Hist.held ((true, v) :: h) true)) =
        preim (spannedLattice (d.fam (Hist.held h true))) (Hist.top d.φ X h true)
          (span ℤ {Hist.drawn d.φ h true v}) := by
      rw [(hh.isBasis_held hd.isLat true).spannedLattice_eq, (Held.isBasis_held hd.isLat true hh.1).spannedLattice_eq]
      rfl
    have proj (c) : Hist.drawn d.φ ((true, v) :: h) true c =
        projAlong (span ℤ {Hist.drawn d.φ h true v}) (Hist.drawn d.φ h true c) := by
      rw [← along_preim (prim.2.le.trans e.le), Hist.drawn, bot]
      exact (projAlong_along (le_preim sat.le _) _).symm
    have step : Bas ((v :: C).map (Hist.drawn d.φ h true)) (block X (d.hist h)) (‖Hist.drawn d.φ h true v‖ :: l) := by
      refine (Bas.single prim.1).append prim.2
        (List.forall_mem_map.2 fun c hc => e.ge ⟨_, mem c hc, rfl⟩) ?_
      simp only [List.map_map, Function.comp_def, ← proj]
      exact hC
    simpa [rear, outNorms, Hist.held, Hist.vectors] using
      hd.bas_lifts hh.1 (List.forall_mem_cons.2 ⟨hh.2.1, mem⟩) step
  | (false, y) :: h, C, l, hh, mem, hC => by
    obtain ⟨sat, e⟩ := Held.chain hd.isLat hh.1 true
    have prim : IsPrim (dual (block X (d.hist h))) (Hist.drawn d.φ h false y) := hh.2.2
    have isLat : IsDiscreteLattice (block X (d.hist h)) := ((Held.defined hh.1).block_spec hd.isLat).1
    obtain ⟨_, hw, gen⟩ := prim.exists_inner_eq_one isLat
    obtain ⟨v, hv, rfl⟩ := mem_along.1 (e.le hw)
    have orth := ((dual_along sat.le).le ((congrArg dual e).le prim.mem)).2
    obtain ⟨gen_mem, gen_inner⟩ := hd.gen h y hh.1 ⟨v, hv, (inner_projAlong orth v).symm.trans gen⟩
    have step : Bas ((C ++ [d.gen h y]).map (Hist.drawn d.φ h true)) (block X (d.hist h))
        (l ++ [‖Hist.drawn d.φ h false y‖⁻¹]) := by
      rw [List.map_append]
      exact dual_step isLat prim (e.ge ⟨_, gen_mem, rfl⟩) ((inner_projAlong orth _).trans gen_inner) hC
    simpa [rear, outNorms, Hist.held, Hist.vectors] using
      hd.bas_lifts hh.1 (List.forall_mem_append.2 ⟨fun c hc => (mem c hc).1, by simpa⟩) step

theorem Sound.ordered (hd : d.Sound n X g) (hh : Held d.φ X h)
    (hC : IsBasis (d.fam C) (block X (d.hist h))) : IsBasis (d.fam (d.ordered h C)) X ∧
      List.ofFn (fun i => ‖gramSchmidt ℝ (d.fam (d.ordered h C)) i‖) =
        outNorms (d.hist h) (List.ofFn fun i => ‖gramSchmidt ℝ (d.fam C) i‖) := by
  have lift (c) (hc : c ∈ C) := hd.lift h true c hh (have ⟨i, hi, e⟩ := List.getElem_of_mem hc; e ▸ hC.mem ⟨i, hi⟩)
  have proj : List.ofFn (d.fam C) = (C.map (d.lift h true)).map (h.drawn d.φ true) := by
    rw [ofFn_comp_get, List.map_map]
    exact List.map_congr_left fun c hc => (lift c hc).2.symm
  exact (hd.bas_lifts hh (List.forall_mem_map.2 fun c hc => (lift c hc).1) ⟨_, _, proj, hC, rfl⟩).isBasis

theorem Sound.out_lifts (hd : d.Sound n X g) (h : Hist V) (C : List V) :
    (d.reduce (d.ordered h C)).Out ⊤ (d.lifts h C) := by
  obtain ⟨_, out, -⟩ := hd.reduce (d.ordered h C)
  rwa [lifts, out.val_eq]

/-- After Algorithm 17.9: the output is a basis of `X`, with these Gram-Schmidt norms. -/
theorem Sound.lifts (hd : d.Sound n X g) (hh : Held d.φ X h)
    (hC : IsBasis (d.fam C) (block X (d.hist h))) : IsBasis (d.fam (d.lifts h C)) X ∧
      List.ofFn (fun i => ‖gramSchmidt ℝ (d.fam (d.lifts h C)) i‖) =
        outNorms (d.hist h) (List.ofFn fun i => ‖gramSchmidt ℝ (d.fam C) i‖) := by
  obtain ⟨_, out, reduced⟩ := hd.reduce (d.ordered h C)
  obtain rfl : d.lifts h C = _ := out.val_eq
  exact (reduced (hd.ordered hh hC).1).imp_right (·.trans (hd.ordered hh hC).2)

omit [FiniteDimensional ℝ F] [NormedAddCommGroup F] [InnerProductSpace ℝ F] in
theorem rep_eq {v} (out : (d.shorten h ς (d.lift h ς x)).Out ⊤ v) : d.rep h ς x = v :=
  have : Nonempty V := ⟨x⟩
  out.val_eq

theorem Sound.out_rep (hd : d.Sound n X g) (h : Hist V) (ς x) : (d.shorten h ς (d.lift h ς x)).Out ⊤ (d.rep h ς x) :=
  have ⟨_, out, _⟩ := hd.shorten h ς (d.lift h ς x)
  rep_eq out ▸ out

theorem Sound.rep (hd : d.Sound n X g) (hh : Held d.φ X h) (hx : d.φ x ∈ P03.side (block X (d.hist h)) ς) :
    d.φ (d.rep h ς x) ∈ h.top d.φ X ς ∧ h.drawn d.φ ς (d.rep h ς x) = d.φ x := by
  obtain ⟨mem, drawn⟩ := hd.lift h ς x hh hx
  obtain ⟨_, out, shortened⟩ := hd.shorten h ς (d.lift h ς x)
  exact rep_eq out ▸ (shortened hh mem).imp_right (·.trans drawn)

theorem Sound.length_side (hd : d.Sound n X g) (hh : Held d.φ X h)
    (hC : IsBasis (d.fam C) (P03.side (block X (d.hist h)) ς)) : C.length = n - h.length := by
  rw [← hC.latticeRank_eq, hh.defined.rk_side hd.isLat hd.rk, Hist.length_vectors]

variable (d P X) in
/-- The invariant of the loops. -/
structure Inv (h : Hist V) : Prop where
  held : Held d.φ X h
  kept : d.Kept h
  le : h.length + rstar P.nb ≤ n + 1
  plus : P.r₁ < n - h.length → ∀ p ∈ h, p.1 = true

theorem Inv.nil (hP : P.Valid) : d.Inv P X [] := ⟨trivial, trivial, by have := hP.ranks; simp; omega, by simp⟩

theorem Inv.cons (hh : d.Inv P X h) (hd : d.Sound n X g) (go : rstar P.nb ≤ n - h.length)
    (plus : P.r₁ < n - h.length → ς = true) (prim : IsPrim (P03.side (block X (d.hist h)) ς) (d.φ x)) :
    d.Inv P X ((ς, d.rep h ς x) :: h) := by
  have rank := sixteen_le_rstar P.nb
  obtain ⟨mem, drawn⟩ := hd.rep hh.held prim.mem
  refine ⟨⟨hh.held, mem, drawn.symm ▸ prim⟩, ⟨hh.kept, x, drawn.symm, hd.out_rep ..⟩, by rw [List.length_cons]; omega,
    fun first => ?_⟩
  have first' : P.r₁ < n - h.length := by rw [List.length_cons] at first; omega
  exact List.forall_mem_cons.2 ⟨plus first', hh.plus first'⟩

variable [Enc V]

omit [FiniteDimensional ℝ F] in
theorem out_withSivp {a b : ℝ} (o : (d.withSivp u C a b).Out ans (some C')) : ∃ v, (u.sivp C).Out ans (some v) ∧
    IsFull (spannedLattice (d.fam C)) (d.fam v) ∧ C' = d.ofFull C v ∧ a * maxGramSchmidtNorm (d.fam C') ^ 2 ≤ b := by
  obtain ⟨_, out, e⟩ := o
  simp only [Alg.bind_eq, Alg.out_bind, Alg.out_step, exists_eq_left] at e
  obtain ⟨e, le⟩ := Option.filter_eq_some_iff.1 e.symm
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨rfl, full⟩ := Option.filter_eq_some_iff.1 hv
  exact ⟨v, out, by simpa using full, rfl, by simpa using le⟩

theorem Sound.out_withSivp (hd : d.Sound n X g) {a b : ℝ} (hC : IsBasis (d.fam C) M)
    (o : (d.withSivp u C a b).Out ans (some C')) :
    IsBasis (d.fam C') M ∧ a * maxGramSchmidtNorm (d.fam C') ^ 2 ≤ b := by
  obtain ⟨v, -, full, rfl, le⟩ := Desk.out_withSivp o
  exact ⟨hC.spannedLattice_eq ▸ (hd.ofFull C v hC.indep full).1, le⟩

variable (d u P ans) in
/-- After `h`, the vector `x` can be drawn with the sign `ς` and the basis `C`. -/
structure Draws (h : Hist V) (ς : Bool) (C : List V) (x : V) : Prop where
  go : rstar P.nb ≤ n - h.length
  sign : (d.sign u P h).Out ans ς
  basis : (d.basis u P h ς).Out ans (some C)
  draw : (u.draw C (d.widthAt P h ς)).Out ans x
  prim : IsPrim (spannedLattice (d.fam C)) (d.φ x)

variable (d u P ans) in
/-- The outputs of an iteration that stops under the condition `stop`. -/
@[expose] def Moves (stop : Prop) (h : Hist V) : Hist V ⊕ Option (Hist V) → Prop :=
  Sum.elim (fun h' => ∃ ς C x, h' = (ς, d.rep h ς x) :: h ∧ d.Draws u P ans h ς C x) fun o => ∀ h' ∈ o, h' = h ∧ stop

open Classical in
theorem Sound.wp_drawStep (hd : d.Sound n X g) {L : Laws S} {p s f} : (d.drawStep u h ς C s).wp (L.fn p) 0 f =
    (u.draw C s).wp (L.fn p) 0 fun x =>
      f (if IsPrim (spannedLattice (d.fam C)) (d.φ x) then .inl ((ς, d.rep h ς x) :: h) else .inr none) := by
  simp only [drawStep, Alg.bind_eq, Alg.wp_bind, Alg.wp_step, decide_eq_true_eq]
  refine congrArg _ (funext fun x => ?_)
  by_cases prim : IsPrim (spannedLattice (d.fam C)) (d.φ x)
  · rw [ite_eq_left prim, ite_eq_left (c := _ ∧ _) prim]
    exact (hd.out_rep h ς x).computed.wp_laws
  · rw [ite_eq_right prim, ite_eq_right (c := _ ∧ _) prim]
    rfl

section
omit [FiniteDimensional ℝ F]

theorem sure_peel [Enc K] {Q R} (run : (d.runFrom u P []).Sure ans Q)
    (h : ∀ o, Q o → R (o.map fun p => d.lifts p.1 p.2)) : (d.peel u P).Sure ans R := by
  refine run.bind ?_
  rintro (_ | p) ho
  · exact .step_bind (.pure (h _ ho))
  · refine .step_bind (.bind (.compute fun _ out => out.val_eq) ?_)
    rintro _ rfl
    exact .step (h _ ho)

theorem wp_peel_zero [Enc K] {E : Fn S} : (d.peel u P).wp E 0 0 = (d.runFrom u P []).wp E 0 0 := by
  refine (Alg.wp_bind ..).trans (congrArg _ (funext ?_))
  rintro (_ | p)
  exacts [rfl, Alg.wp_compute_zero]

private theorem abides_drawStep {stop ok} (draw : ∀ C s, (u.draw C s).Asks ans ok) (go : rstar P.nb ≤ n - h.length)
    (sign : (d.sign u P h).Out ans ς) (basis : (d.basis u P h ς).Out ans (some C)) :
    (d.drawStep u h ς C (d.widthAt P h ς)).Abides ans ok (d.Moves u P ans stop h) := by
  refine .bind (.of_asks (draw _ _)) fun x drawn => .step_bind ?_
  split
  · exact .step_bind (.bind (.of_asks .none) fun v out => .step ⟨ς, C, x, rep_eq (Alg.out_compute.1 out) ▸ rfl, go,
      sign, basis, drawn, @of_decide_eq_true _ (_) ‹_›⟩)
  · exact .pure nofun

private theorem asks_withSivp {a b ok} (asks : (u.sivp C).Asks ans ok) : (d.withSivp u C a b).Asks ans ok :=
  asks.bind fun _ _ => .step_bind (.step_bind .step)

omit [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Enc V] in
theorem widthAt_first (first : P.r₁ < n - h.length) (ς) : d.widthAt P h ς = d.first h := ite_eq_left first

omit [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Enc V] in
theorem widthAt_second (second : ¬P.r₁ < n - h.length) : d.widthAt P h ς = d.width h ς (d.side h ς) :=
  ite_eq_right second

variable [Enc K]

theorem abides_stepOne {ok} (draw : ∀ C s, (u.draw C s).Asks ans ok) (hP : rstar P.nb ≤ P.r₁) :
    (d.stepOne u P h).Abides ans ok (d.Moves u P ans (¬P.r₁ < n - h.length) h) := by
  refine .step_bind ?_
  split_ifs with first
  · refine .bind (.of_asks .none) fun C computed => .step_bind (.step_bind ?_)
    rw [← widthAt_first first true]
    exact abides_drawStep draw (by omega) (by simp [sign, first]) (by simpa [basis, first] using computed)
  · exact .pure fun _ e => ⟨(Option.some.inj e).symm, first⟩

theorem abides_stepTwo {ok} (draw : ∀ C s, (u.draw C s).Asks ans ok) (flip : ∀ s, (u.flip s).Asks ans ok)
    (hA : ∀ ς, (u.sivp (d.side h ς)).Asks ans ok) (second : ¬P.r₁ < n - h.length) :
    (d.stepTwo u P h).Abides ans ok (d.Moves u P ans (¬rstar P.nb ≤ n - h.length) h) := by
  refine .step_bind ?_
  split_ifs with go
  · refine .step_bind (.step_bind (.bind (.of_asks (flip _)) fun ς flipped => .step_bind ?_))
    have side : (d.sideStep u h ς (d.side h ς)).Abides ans ok (d.Moves u P ans (¬rstar P.nb ≤ n - h.length) h) := by
      refine .step_bind (.bind (.of_asks (asks_withSivp (hA ς))) ?_)
      rw [← widthAt_second second]
      rintro (_ | C) sivp
      · exact .pure nofun
      · exact abides_drawStep draw go (by rwa [sign, ite_eq_right second]) (by rwa [basis, ite_eq_right second])
    cases ς
    exacts [.step_bind side, side]
  · exact .pure fun _ e => ⟨(Option.some.inj e).symm, go⟩

end

variable [Enc K] in
/-- Steps 1 and 2 have the same form: a sign, a basis, a vector. -/
theorem Sound.wp_runFrom_le (hd : d.Sound n X g) {L : Laws S} {p : S.Query → ℝ≥0∞} {f} (hP : rstar P.nb ≤ P.r₁) :
    (d.runFrom u P h).wp (L.fn p) 0 f ≤ if rstar P.nb ≤ n - h.length then
      ((d.sign u P h).bind (d.afterSign u P h)).wp (L.fn p) 0
        (Sum.elim (fun h' => (d.runFrom u P h').wp (L.fn p) 0 f) fun _ => f none)
      else (d.stepThree u h).wp (L.fn p) 0 f := by
  have second {h : Hist V} (e : ¬P.r₁ < n - h.length) : (d.runFrom u P h).wp (L.fn p) 0 f =
      ((Alg.loop (d.stepTwo u P) h).andThen (d.stepThree u)).wp (L.fn p) 0 f := by
    rw [runFrom, Alg.andThen, Alg.wp_bind, Alg.wp_loop_eq (L.good p), zero_add, stepOne, Alg.bind_eq, Alg.wp_bind,
      Alg.wp_step, ite_eq_right e]
    rfl
  by_cases first : P.r₁ < n - h.length
  · rw [ite_eq_left (by omega), runFrom, Alg.andThen, Alg.wp_bind, Alg.wp_loop_eq (L.good p), zero_add]
    simp only [stepOne, sign, afterSign, basis, widthAt, first, ite_true, Alg.pure_eq, Alg.bind_eq, Alg.wp_bind,
      Alg.wp_pure, Alg.wp_step, Option.elim, hd.wp_drawStep]
    refine Alg.wp_mono (L.good p) fun C _ => Alg.wp_mono (L.good p) fun x _ => ?_
    split <;> rfl
  rw [second first, Alg.andThen, Alg.wp_bind, Alg.wp_loop_eq (L.good p), zero_add]
  simp only [stepTwo, Alg.bind_eq, Alg.wp_bind, Alg.wp_step]
  split_ifs with go
  swap
  · rfl
  simp only [sign, first, ite_false, Alg.wp_bind, Alg.wp_step]
  refine Alg.wp_mono (t := u.flip _) (L.good p) fun ς _ => ?_
  have either (g) : (if ς = true then d.sideStep u h true (d.side h true) else
      (Alg.step [23, 3, 2, 4] (d.side h false)).bind (d.sideStep u h false)).wp (L.fn p) 0 g =
        (d.sideStep u h ς (d.side h ς)).wp (L.fn p) 0 g := by
    cases ς <;> simp only [Bool.false_eq_true, ite_true, ite_false, Alg.wp_bind, Alg.wp_step]
  rw [either]
  simp only [sideStep, afterSign, basis, widthAt, first, ite_false, Alg.bind_eq, Alg.wp_bind, Alg.wp_step]
  refine Alg.wp_mono (t := d.withSivp ..) (L.good p) ?_
  rintro (_ | C) -
  · simp only [Option.elim, Alg.pure_eq, Alg.wp_pure, Sum.elim_inr, le_refl]
  simp only [Option.elim, hd.wp_drawStep]
  refine Alg.wp_mono (L.good p) fun x _ => ?_
  split
  · exact (second (h := (ς, d.rep h ς x) :: h) (by rw [List.length_cons]; omega)).ge
  · simp only [Alg.wp_pure, Sum.elim_inr, le_refl]

omit [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Enc V] in
theorem sign_first (first : P.r₁ < n - h.length) (o : (d.sign u P h).Out ans ς) : ς = true := by
  rwa [sign, ite_eq_left first] at o

/-- The sampler gets a basis of the block or its dual, with a bound for the Gram-Schmidt norms. -/
theorem Inv.out_basis (hh : d.Inv P X h) (hd : d.Sound n X g) (hς : P.r₁ < n - h.length → ς = true)
    (o : (d.basis u P h ς).Out ans (some C)) : IsBasis (d.fam C) (P03.side (block X (d.hist h)) ς) ∧
      if P.r₁ < n - h.length then maxGramSchmidtNorm (d.fam C) ≤ g
      else d.val d.om2 * maxGramSchmidtNorm (d.fam C) ^ 2 ≤ d.val (d.widthAt P h ς) := by
  unfold basis at o
  split_ifs at o ⊢ with first
  · obtain ⟨_, computed, ⟨⟩⟩ := o
    exact hς first ▸ hd.quot h hh.held (hh.plus first) _ (Alg.out_compute.1 computed)
  · exact hd.out_withSivp (hd.side h ς hh.held) o

theorem Inv.draws (hd : d.Sound n X g) (hh : d.Inv P X h) (o : d.Draws u P ans h ς C x) :
    d.Inv P X ((ς, d.rep h ς x) :: h) :=
  hh.cons hd o.go (sign_first · o.sign) ((hh.out_basis hd (sign_first · o.sign) o.basis).1.spannedLattice_eq ▸ o.prim)

variable (d u P X ans) in
/-- What holds of a run that does not return `⊥`. -/
structure Ends (h : Hist V) (C : List V) : Prop where
  inv : d.Inv P X h
  out : (d.withSivp u (d.side h true) 1 (d.val (d.lastAt h))).Out ans (some C)
  length : h.length + rstar P.nb = n + 1
  basis : IsBasis (d.fam C) (block X (d.hist h))
  last : maxGramSchmidtNorm (d.fam C) ^ 2 ≤ d.val (d.lastAt h)

/-- A loop of Peel keeps the invariant, a property `R` of the steps and a property `I` of the length. -/
theorem Sound.abides_loop {R b ok} {I stop : ℕ → Prop} (hd : d.Sound n X g)
    (hb : ∀ h : Hist V, d.Inv P X h → h.All R → I h.length →
      (b h).Abides ans ok (d.Moves u P ans (stop h.length) h)) (hI : ∀ l, I l → I (l + 1))
    (hR : ∀ h ς C x, d.Inv P X h → d.Draws u P ans h ς C x → R h ς (d.rep h ς x))
    (hh : d.Inv P X h ∧ h.All R ∧ I h.length) :
    (Alg.loop b h).Abides ans ok fun o => ∀ h' ∈ o, d.Inv P X h' ∧ h'.All R ∧ stop h'.length := by
  refine .loop (fun h => d.Inv P X h ∧ Hist.All R h ∧ I h.length) hh fun h ⟨inv, all, len⟩ =>
    (hb h inv all len).imp ?_
  rintro (h' | _) moves
  · obtain ⟨ς, C, x, rfl, draws⟩ := moves
    exact ⟨inv.draws hd draws, ⟨all, hR h ς C x inv draws⟩, hI _ len⟩
  · intro h' e
    obtain ⟨rfl, stop⟩ := moves h' e
    exact ⟨inv, all, stop⟩

variable [Enc K]

section
variable {R : Hist V → Bool → V → Prop} (hd : d.Sound n X g) (hP : P.Valid)
  (hR : ∀ h ς C x, d.Inv P X h → d.Draws u P ans h ς C x → R h ς (d.rep h ς x))
include hd hP hR

/-- The end of a run, and its calls: `𝒜` is run on bases of the blocks of steps 2 and 3 and of their duals. -/
theorem Sound.abides_run {ok} (draw : ∀ C s, (u.draw C s).Asks ans ok) (flip : ∀ s, (u.flip s).Asks ans ok)
    (hA : ∀ h ς, d.Inv P X h → h.All R → ¬P.r₁ < n - h.length → (u.sivp (d.side h ς)).Asks ans ok) :
    (d.runFrom u P []).Abides ans ok fun o => ∀ p ∈ o, d.Ends u P X ans p.1 p.2 ∧ p.1.All R := by
  refine (hd.abides_loop (I := ⊤) (stop := fun l => ¬P.r₁ < n - l) (fun _ _ _ _ => abides_stepOne draw hP.rstar_le)
    (fun _ => id) hR ⟨.nil hP, trivial, trivial⟩).andThen fun h₁ one => ?_
  refine (hd.abides_loop (I := fun l => ¬P.r₁ < n - l) (stop := fun l => ¬rstar P.nb ≤ n - l)
    (fun h inv all second => abides_stepTwo draw flip (hA h · inv all second) second) (by omega) hR one).andThen
      fun h ⟨inv, all, stop⟩ => ?_
  have ranks := hP.ranks
  refine .step_bind (.step_bind (.map (.of_asks (asks_withSivp (hA h true inv all (by omega)))) ?_))
  rintro (_ | C) three _ ⟨⟩
  obtain ⟨basis, last⟩ := hd.out_withSivp (hd.side _ true inv.held) three
  have length : h.length + rstar P.nb = n + 1 := by
    have := inv.le
    omega
  exact ⟨⟨inv, three, length, basis, by rwa [one_mul] at last⟩, all⟩

theorem Sound.run_sure : (d.runFrom u P []).Sure ans fun o => ∀ p ∈ o, d.Ends u P X ans p.1 p.2 ∧ p.1.All R :=
  (hd.abides_run (ok := ⊤) hP hR (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) fun _ _ _ _ _ _ _ => trivial).sure

end

/-- The output of Peel is a basis of `X`, or `⊥`. -/
theorem Sound.peel_sure (hd : d.Sound n X g) (hP : P.Valid) :
    (d.peel u P).Sure ans fun o => ∀ A ∈ o, IsBasis (d.fam A) X := by
  refine sure_peel (hd.run_sure (R := ⊤) hP fun _ _ _ _ _ _ => trivial) fun o ho A e => ?_
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 e
  exact (hd.lifts (ho p hp).1.inv.held (ho p hp).1.basis).1

/-- Step 4 is a computation. -/
theorem Sound.prob_peel {L : Laws S} (hd : d.Sound n X g) (Q : Option (List V) → Prop) :
    (d.peel u P).prob L Q = (d.runFrom u P []).prob L fun o => Q (o.map fun p => d.lifts p.1 p.2) := by
  refine (Alg.wp_bind ..).trans (congrArg _ (funext ?_))
  rintro (_ | p)
  exacts [rfl, (hd.out_lifts p.1 p.2).computed.prob_bind _ Q]

/-- A run of Peel contains at most `r₁ - r_* + 2` runs of `𝒜`, on bases of rank at most `r₁`. -/
theorem Sound.peel_wp {L : Laws S} {p : S.Query → ℝ≥0∞} {y : ℝ≥0∞} (hd : d.Sound n X g) (hP : P.Valid)
    (draw : ∀ C s, (u.draw C s).wp (L.fn p) 0 0 ≤ 0) (flip : ∀ s, (u.flip s).wp (L.fn p) 0 0 ≤ 0)
    (hA : ∀ C, LinearIndependent ℝ (d.fam C) → C ≠ [] → C.length ≤ P.r₁ → (u.sivp C).wp (L.fn p) 0 0 ≤ y) :
    (d.peel u P).wp (L.fn p) 0 0 ≤ (P.r₁ - rstar P.nb + 2 : ℕ) * y := by
  let runs (l : ℕ) : ℕ := min (n - l) P.r₁ + 1 - rstar P.nb + 1
  have ranks := hP.ranks
  suffices ∀ k (h : Hist V), d.Inv P X h → n - h.length = k → (d.runFrom u P h).wp (L.fn p) 0 0 ≤ runs h.length * y from
    (wp_peel_zero.trans_le (this _ [] (.nil hP) rfl)).trans
      (mul_le_mul_left (Nat.cast_le.2 (by simp only [runs]; omega)) y)
  intro k
  induction k using Nat.strong_induction_on with | _ k ih
  rintro h hh rfl
  have sivp (ς) (second : ¬P.r₁ < n - h.length) : (u.sivp (d.side h ς)).wp (L.fn p) 0 0 ≤ y := by
    have len := hd.length_side hh.held (hd.side h ς hh.held)
    have le := hh.le
    exact hA _ (hd.side h ς hh.held).indep (List.ne_nil_of_length_pos (by omega)) (by omega)
  refine (hd.wp_runFrom_le hP.rstar_le).trans ?_
  split_ifs with go
  swap
  · exact (sivp true (by omega)).trans (le_mul_of_one_le_left zero_le (Nat.one_le_cast.2 (Nat.le_add_left ..)))
  have then_le {α} {t : Alg S α} {f : α → ℝ≥0∞} {a b : ℝ≥0∞} (cost : t.wp (L.fn p) 0 0 ≤ a)
      (rest : ∀ x, t.Out L.ans x → f x ≤ b) : t.wp (L.fn p) 0 f ≤ b + a :=
    (Alg.wp_le_add (g := 0) (L.good p) fun x out => (rest x out).trans le_self_add).trans (add_le_add_right cost b)
  have sign : (d.sign u P h).wp (L.fn p) 0 0 ≤ 0 := by
    unfold sign
    split
    exacts [le_rfl, flip _]
  have basis (ς) : (d.basis u P h ς).wp (L.fn p) 0 0 ≤ if P.r₁ < n - h.length then 0 else y := by
    unfold basis
    split
    exacts [Alg.wp_compute_zero.le, sivp ς ‹_›]
  refine (then_le sign fun ς hς => then_le (b := runs (h.length + 1) * y + 0) (basis ς) ?_).trans ?_
  · rintro (_ | C) hC
    · exact zero_le
    refine hd.wp_drawStep.trans_le (then_le (draw ..) fun x hx => ?_)
    split
    exacts [ih _ (by rw [List.length_cons]; omega) _ (hh.draws hd ⟨go, hς, hC, hx, ‹_›⟩) rfl, zero_le]
  · split_ifs with first
    · simp [show runs (h.length + 1) = runs h.length by simp only [runs]; omega]
    · simp [show runs h.length = runs (h.length + 1) + 1 by simp only [runs]; omega, add_mul]

end Desk

/-! ## The algorithm with real numbers -/

variable {P : PeelPar n} {t : ℝ} {X : Submodule ℤ F}

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
private theorem epsilon_list {Q : ∀ k, (Fin k → F) → Prop} (h : ∃ b : Fin k → F, Q k b) :
    Q _ (Classical.epsilon fun C : List F => Q _ C.get).get :=
  have ⟨b, hb⟩ := h
  Classical.epsilon_spec (p := fun C : List F => Q _ C.get) ⟨List.ofFn b,
    (congrArg (fun s : Σ k, Fin k → F => Q s.1 s.2) (List.ofFn_inj'.1 (List.ofFn_get (List.ofFn b)))).mpr hb⟩

theorem Desk.sound_ideal {B : Fin n → F} (hB : IsBasis B X) :
    (Desk.ideal P t X B).Sound n X (maxGramSchmidtNorm B) := by
  refine ⟨hB.isLat, hB.latticeRank_eq, fun _ _ => id, fun _ x _ => ⟨x, rfl⟩, fun _ => ⟨_, rfl⟩, fun h hh pos =>
    .pure ?_,
    fun h ς hh => ?_, fun C v hC hv => ?_, fun h ς x hh hx => ?_, fun _ _ v => ⟨v, rfl, fun _ mem => ⟨mem, rfl⟩⟩,
    fun h y _ => Classical.epsilon_spec, fun A => ⟨A, rfl, fun hA => ⟨hA, rfl⟩⟩⟩
  · obtain ⟨sat, e⟩ := hh.defined.chain
    rw [blockTop_eq (Hist.forall_sign_vectors pos)] at sat e
    exact epsilon_list (Q := fun _ b => IsBasis b _ ∧ maxGramSchmidtNorm b ≤ _) (e ▸ (hB.quotient sat).2)
  · exact epsilon_list (Q := fun _ b => IsBasis b _) (exists_isBasis (isLat_side (hh.defined.block_spec hB.isLat).1 ς))
  · obtain ⟨b, h₁, h₂⟩ := exists_isBasis_gramSchmidtVector_le (isLat_span hC) hv
    exact epsilon_list (Q := fun _ b => IsBasis b _ ∧ maxGramSchmidtNorm b ≤ _)
      ⟨b, h₁, maxGramSchmidtNorm_le (maxGramSchmidtNorm_nonneg _) fun i => (h₂ i).trans
        (norm_gramSchmidtVector_le_maxGramSchmidtNorm _ i)⟩
  · exact Classical.epsilon_spec ((hh.chain hB.isLat ς).2.le hx)

end QL.P03
