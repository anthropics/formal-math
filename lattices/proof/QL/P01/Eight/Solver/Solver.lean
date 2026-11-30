/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Eight.Solver.InputPoly
import QL.Cited.LS19.Main.Decompose
import QL.Close.Format.Marks
import QL.Algo.Lattice.Routines
public import QL.Cited.LS19.Main.Fast
public import QL.P01.Eight.Isometry.Standard

/-! # The main theorem (LS19, Theorem 1.5) -/

public section

namespace QL.LS

open Matrix QL.Eight QL.Pair Alg Routines

attribute [local instance] Input.action

/-- An isomorphism onto the standard lattice has small integer entries. -/
private theorem exists_int_of_ok {x : CMData} (valid : lsTask.Valid x) {o} (ok : lsTask.Ok x o) : ∀ φ ∈ o,
    ∃ Φ : Mat x.n x.m, (∀ i j, |Φ i j| ≤ (gramOf x.table x.bar).trace ^ x.n * x.G.trace) ∧ φ = ratM Φ := by
  obtain ⟨A, _, bar, b, ρ, h⟩ := valid
  intro φ hφ
  have isometry := h.traceForm_eq ▸ ((ok A bar b ρ h).1 φ hφ).isometry
  obtain ⟨Φ, rfl⟩ := exists_int_of_mulVec_mem_std fun _ => isometry.mulVec_mem
  refine ⟨Φ, fun i j => ?_, rfl⟩
  have length : Φ.col j ⬝ᵥ gramOf x.table x.bar *ᵥ Φ.col j = x.G j j := by
    have entry := congrFun₂ isometry.form j j
    rw [← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul] at entry
    rw [← Int.cast_injective entry, dotProduct_mulVec]
    rfl
  have definite : (ratM (gramOf x.table x.bar)).PosDef := h.traceForm_eq ▸ (h.order.standard b).posDef
  have bound : Φ i j ^ 2 ≤ _ := sq_le_of_isForm (posDef_map_intCast_iff.1 definite) (Φ.col j) i
  have diagonal : x.G j j ≤ x.G.trace := Finset.single_le_sum (f := fun j => x.G j j)
    (fun j _ => (Int.cast_pos (R := ℚ).1 h.lattice.posDef.diag_pos).le) (Finset.mem_univ j)
  have trace_nonneg : 0 ≤ (gramOf x.table x.bar).trace :=
    Finset.sum_nonneg fun k _ => (Int.cast_pos (R := ℚ).1 definite.diag_pos).le
  calc |Φ i j| ≤ Φ i j ^ 2 := (Int.le_self_sq _).trans_eq (sq_abs _)
    _ ≤ _ := bound.trans (by rw [length]; gcongr)

variable [Routines]

private theorem sure_toStandard {S : Interface} {ans : AllowedAnswers S} {x : CMData} (valid : lsTask.Valid x)
    {X : Input x} (hX : X.Is) :
    (toStandard X X.basis (Algebra.traceMatrix ℚ (basisQ X.carrier))⁻¹ : Alg S _).Sure ans (lsTask.Ok x) := by
  have realized {A : Type} [CommRing A] {bar : A ≃+* A} {b ρ} (h : x.Gives bar b ρ) {φ}
      (iso : IsAIso (ratM x.G) (integerVectors _) ρ (traceForm bar b) (integerVectors _) (regular b) φ) : ∃ e,
        X.Realizes e 1 :=
    let ⟨_, _, inverse⟩ := iso.exists_inv h.lattice.posDef
    ⟨_, Input.realizes_one hX h inverse⟩
  walk [toStandard, sure_realize hX valid, sure_shortVector]
  · next h => exact fun A _ bar b ρ hx => ⟨nofun, fun _ φ iso =>
      let ⟨e, he⟩ := realized hx iso; nomatch h.2 ⟨e, 1, .one, he⟩⟩
  · next h => exact (h.1 _ rfl).1
  · next h _ short =>
    obtain ⟨hL, he⟩ := h.1 _ rfl
    refine fun A _ bar b ρ hx => ⟨nofun, fun _ φ iso => ?_⟩
    obtain ⟨e', he'⟩ := realized hx iso
    obtain ⟨u, -, -, same⟩ := he.exists_unit he' hL.pos IdealLattice.Invertible.one.pos
    exact nomatch short.2 ⟨_, same ▸ IdealLattice.short_one.scale u⟩
  · next e L h _ z short =>
    obtain ⟨hL, he⟩ := h.1 _ rfl
    have hz := short.1 z rfl
    refine fun A _ bar b ρ hx => ⟨fun φ hφ => ?_, nofun⟩
    have iso := (Input.Realizes.of_scale (hz.isUnit hL) (hz.eq_scale hL ▸ he)).isAIso hX hx
    obtain ⟨ψ, left, inverse⟩ := iso.exists_inv (hx.order.standard b).posDef
    obtain ⟨_, -, right⟩ := iso.isometry.exists_inv (hx.order.standard b).posDef
    obtain rfl : pinv (X.orbitMatrix (z • e)) = φ := by
      simpa only [Option.mem_some_iff, Input.orbitMatrix, smul_smul] using hφ
    rwa [pinv_eq_of_mul_eq_one left right]

/-- LS19, Algorithm 18.6, after the reduction of Section 3, is correct. -/
theorem sure_isomorphism {S : Interface} {ans : AllowedAnswers S} {x : CMData} (valid : lsTask.Valid x) :
    (isomorphism x : Alg S _).Sure ans (lsTask.Ok x) :=
  have pos := posDef_gramOf valid
  .step_bind ((sure_lllTextInt pos).bind fun _ reduces =>
    .step_bind (sure_toStandard valid (input_spec valid (reduces ▸ (lllBasis_spec pos).1))))

/-- The vector `e₂` of Algorithm 10.10 corresponds to `1`. -/
private theorem realize_normalized {S : Interface} {ans : AllowedAnswers S} {x : CMData} (valid : lsTask.Valid x)
    {X : Input x} (hX : X.Is) :
    (realize X (Algebra.traceMatrix ℚ (basisQ X.carrier))⁻¹ : Alg S _).Sure ans fun o => ∀ p ∈ o,
      let e := (generator (.span {(2 : order X.carrier)}) X.lattice).getD 0
      p.1 = e ∧ Normalized (2 ^ leafCount ⌈(ratM x.G).bilin e e⌉₊) p.2 := by
  have found : (realize X (Algebra.traceMatrix ℚ (basisQ X.carrier))⁻¹ : Alg S _).Sure ans fun o => ∀ p ∈ o,
      p.1 ∈ generator (.span {(2 : order X.carrier)}) X.lattice := by
    walk [realize]
    exact fun p hp => Option.some.inj (Option.ite_none_right_eq_some.1 hp).2 ▸ ‹_›
  intro o out p hp
  obtain ⟨hL, he⟩ := (sure_realize hX valid o out).1 p hp
  have generates := (generator_spec hX.fg_lattice cardQuot_span_two_ne_zero).1 _ (found o out p hp)
  rw [found o out p hp, Option.getD_some]
  refine ⟨rfl, hL, (he.mem 1).2 (by simpa using generates.mem), ?_⟩
  rw [← he.form, one_smul]
  exact (Nat.le_ceil _).trans (mod_cast le_of_leafCount le_rfl)

section Time

/-- LS19, Definition 7.1. -/
private def Regular {x : CMData} (X : Input x) (e : Fin x.m → ℚ) : Prop := Function.Injective fun a : X.carrier => a • e

variable [Routines.Fast] {pace : Pace} {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
  {ans : ∀ i, AllowedAnswers (S i)} {x : Γ.ι → CMData} {X : ∀ i, Input (x i)} (hx : Poly Γ x) (valid : ∀ i, (x i).Valid)
  (hX : ∀ i, (X i).Is)
include hx valid

omit [Routines] [Routines.Fast] valid in
private theorem acts_input (hX : ∀ i, (X i).Is) (basis : Poly Γ fun i => (X i).basis)
    (inverse : Poly Γ fun i => pinv (of fun j k => coordQ ((X i).basis k) j)) :
    PolySMul Γ (fun i => (X i).carrier) fun i => Fin (x i).m → ℚ :=
  poly_input_smul hx.weaken (fun p => hX p.1) basis.weaken inverse.weaken (by poly) (by poly)

omit [Routines] [Routines.Fast] hx valid in
/-- Step (v) of Algorithm 10.10. -/
@[poly 2000] private theorem poly_test {K V : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)]
    [∀ i, Algebra ℚ (K i)] [∀ i, CMOrder (K i)] [∀ i, Enc (V i)] {I : ∀ i, Submodule (order (K i)) (K i)} {z : ∀ i, K i}
    {e : ∀ i, V i} [∀ i, Decidable (I i * conjugate (I i) * .span _ {z i} = 1)] (h1 : Poly Γ fun i => (1 : K i))
    (hI : Poly Γ I) (hz : Poly Γ z) (he : Poly Γ e) (fg : ∀ i, (I i).FG) :
    Poly Γ (β := fun i => Option (V i × IdealLattice (K i))) fun i =>
      if I i * conjugate (I i) * .span _ {z i} = 1 then some (e i, I i, Ring.inverse (z i)) else none := by
  have product i : (I i * conjugate (I i)).FG := (fg i).mul (fg_conjugate (fg i))
  have whole i : (I i * conjugate (I i) * .span _ {z i}).FG := (product i).mul (Submodule.fg_span_singleton _)
  have held : Poly Γ fun i => if I i * conjugate (I i) * .span _ {z i} = 1 then
      some (e i, I i, Ring.inverse (z i), z i) else none :=
    .ite' (by poly) (.some (he.mk (hI.mk ((TableAlg.poly_inverse hz h1).mk hz)))) .none
  refine held.of_enc fun i => ?_
  split_ifs with passes
  · obtain ⟨y, -, unit⟩ := Submodule.mem_mul_span_singleton.1 (passes.ge (Submodule.one_le.1 le_rfl))
    exact congrArg (fun y => enc (some (e i, I i, Ring.inverse (z i), y)))
      (Ring.inverse_inverse (IsUnit.of_mul_eq_one_right _ unit)).symm
  · rfl

attribute [local poly] poly_traces in
omit valid in
include hX in
/-- LS19, Proposition 10.11: the time. -/
theorem feas_realize (one : Poly Γ fun i => (1 : (X i).carrier)) (basis : Poly Γ fun i => (X i).basis)
    (inverse : Poly Γ fun i => pinv (of fun j k => coordQ ((X i).basis k) j))
    (hT : Poly Γ fun i => (Algebra.traceMatrix ℚ (basisQ (X i).carrier))⁻¹) :
    Feas Γ (pace := pace) ans fun i => realize (X i) (Algebra.traceMatrix ℚ (basisQ (X i).carrier))⁻¹ := by
  have lattice := poly_input_lattice hx hX
  have act := acts_input hx hX basis inverse
  have fg i := (hX i).fg_lattice
  unfold realize
  refine Feas.step_sure (fun i (b : Bool) => ¬b → (x i).m = rank (X i).carrier) (by poly) (by simp) ?_
  refine .ite (by poly) (by poly) ?_
  refine Feas.step_sure (fun _ o => ∀ e ∈ o, Regular (X _) e) (by poly) (fun p e he => ?_) ?_
  · have generates := (generator_spec (fg _) cardQuot_span_two_ne_zero).1 e he
    exact ((hX _).bijective_smul (p.1.2.2 p.2) generates).1
  poly [poly_preimage (fun p => hX _)]
  case regular => exact fun p => p.1.2.2 _ p.2.2
  case fg =>
    exact fun p => (congrArg Submodule.FG (out_step.1 p.1.2.2)).mpr
      ((hX _).fg_preimage (p.1.1.1.2.2 _ p.1.1.2.2))

include hX in
private theorem feas_toStandard {b : ∀ i, Fin (x i).n → (X i).carrier}
    (one : Poly Γ fun i => (1 : (X i).carrier)) (hb : Poly Γ b) (same : ∀ i, b i = (X i).basis)
    (inverse : Poly Γ fun i => pinv (of fun j k => coordQ ((X i).basis k) j))
    (hT : Poly Γ fun i => (Algebra.traceMatrix ℚ (basisQ (X i).carrier))⁻¹) :
    Feas Γ (pace := pace) ans fun i => toStandard (X i) (b i) (Algebra.traceMatrix ℚ (basisQ (X i).carrier))⁻¹ := by
  have act := acts_input hx hX (hb.congr same) inverse
  have tables : Poly Γ fun i => (x i).table := by poly
  have cube : PBd Γ fun i => rank (X i).carrier ^ 3 := tables.leafCount.of_le fun i =>
    (mul_mul_le_leafCount (x i).table).trans_eq' (by rw [rank_input (hX i)]; ring)
  have realized :
      Feas Γ (pace := pace) ans fun i => realize (X i) (Algebra.traceMatrix ℚ (basisQ (X i).carrier))⁻¹ := by
    have zero : Poly Γ fun i => (0 : Fin (x i).m → ℚ) := by poly
    have vector := (Fast.input_generator hx hX one (hb.congr same) inverse (poly_input_lattice hx hX)).option_getD zero
    exact (feas_realize hx hX one (hb.congr same) inverse hT).resize_sure
      (vector.small.prod (small_normalized_of_cube one cube (Poly.leafCount (by poly)))).option
      fun i => realize_normalized (valid i) (hX i)
  poly [toStandard]
  exact fun p => ((sure_realize (hX _) (valid _) _ p.1.2.2).1 _ p.2.2).1

/-- It runs in polynomial time. -/
theorem feas_isomorphism : Feas Γ (pace := pace) ans fun i => isomorphism (x i) := by
  have bound : Poly Γ fun i => (gramOf (x i).table (x i).bar).trace ^ (x i).n * (x i).G.trace := by poly
  have entries : Small Γ (fun i => Mat (x i).n (x i).m) fun i Φ =>
      ∀ k j, |Φ k j| ≤ (gramOf (x i).table (x i).bar).trace ^ (x i).n * (x i).G.trace := by size
  have small := (entries.image (f := fun _ => ratM) (by poly [ratM])).option
  refine .resize_sure ?_ small fun i => (sure_isomorphism (valid i)).mono fun _ => exists_int_of_ok (valid i)
  have pos i := posDef_gramOf (valid i)
  simp only [isomorphism, bind_eq]
  keep gram := by poly
  keep reduced := feas_lllTextInt gram pos, fun i => sure_lllTextInt (pos i)
  keep held := Fast.input_basis hx reduced (fun _ => rfl) valid
  have change := Fast.input_change hx reduced (fun _ => rfl) valid
  exact feas_toStandard hx valid (fun i => input_spec (valid i) (lllBasis_spec (pos i)).1) held.fst held.snd.fst
    (fun _ => rfl) change held.snd.snd

end Time

/-- The algorithm makes no calls; the event `tick` counts the call of it. -/
@[expose] noncomputable def runIsomorphism (x : CMData) : Alg runSig (lsSig.Answer x) :=
  tick.bind fun _ => (isomorphism (S := noInterface) x).subst fun q : Empty => q.elim

/-- LS19, Theorem 1.5, in the form that Corollary 39.8 uses. -/
theorem solves_isomorphism [Routines.Fast] : lsTask.Solves runIsomorphism 1 1 := by
  let silent : Task noInterface := ⟨nofun, nofun, nofun, nofun⟩
  have none : silent.Solves (fun q : Empty => q.elim) 1 1 := by
    let (q : (Ctx.asked noInterface silent.Valid).ι) : Enc (noInterface.Answer q.1) := InterfaceCode.a q.1
    have empty :
        Timed (.asked noInterface silent.Valid) runAll (fun q => .pure (q.1.elim : noInterface.Answer q.1)) 1 1 :=
      .pure (.of_enc (.const ()) fun q => q.1.elim)
    exact ⟨⟨nofun, nofun⟩, empty.congr fun q => q.1.elim, nofun, nofun⟩
  have input : Poly (.asked lsSig lsTask.Valid) fun q => q.1 := ⟨.inp, .sz⟩
  have brisk {ans} :=
    feas_isomorphism (pace := .brisk) (S := fun _ => noInterface) (ans := fun _ => ans) input fun q => q.2
  obtain ⟨E, hE, events⟩ := (brisk (ans := silent.ans)).events
  exact .of_text none.served none.refines (fun _ => nofun)
    ⟨fun _ => sure_isomorphism, fun _ _ => (prob_eq_zero fun _ _ h => h trivial).trans_le zero_le⟩
    (fun _ => brisk.feas) hE events (.const 1) (fun _ => nofun) fun _ _ => ⟨le_rfl, zero_lt_one⟩

end QL.LS
