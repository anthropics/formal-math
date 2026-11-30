/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Adjoint.Chains.Adapted
public import QL.P01.Pair.Height
import QL.Data.ZModule.Smith
import QL.Data.Sizes.Rules
import QL.Data.ZModule.Size
public import QL.Data.Matrix.Low

/-! # Adapted bases and strings of bits in polynomial time (Definition 35.4) -/

public section

namespace QL.Poly

open Pair

variable {Γ : Ctx} {M : Γ.ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)] [∀ i, QCoord (M i)]
  [∀ i, Enc (M i)] [PCoord M] {D κ n : Γ.ι → ℕ} {ε : ∀ i, Fin (D i) → ℕ} {x : ∀ i, Fin (D i) → M i}

@[poly] theorem places (hκ : PolyU Γ κ) (hε : Poly Γ ε) : Poly Γ fun i => places (κ i) (ε i) := by
  have e (a b : ℕ) : a - b = a - min a b := by omega
  simp only [Pair.places, e (_ + 1) (ε _ _)]
  poly

private theorem le_of_places {D κ k : ℕ} {ε : Fin D → ℕ} {p} (h : (Pair.places κ ε)[k]? = .some p) : p.2 ≤ κ + 1 :=
  (mem_places.1 (List.mem_of_getElem? h)).le.trans (Nat.sub_le ..)

@[poly] theorem coordBits {z : ∀ i, Fin (D i) → ℤ} (hκ : PolyU Γ κ) (hε : Poly Γ ε) (hn : PolyU Γ n) (hz : Poly Γ z) :
    Poly Γ fun i => coordBits (κ i) (ε i) (n i) (z i) := by
  refine resize_small ?_ (.finPi hn.bd (.zmod (const 2))) fun _ _ => trivial
  poly [Pair.coordBits]
  exact PolyU.of_le var.snd hκ.un_succ.weaken⁺ fun p => le_of_places p.2.2

theorem ofBits {b : ∀ i, F2.V (n i)} (h0 : Poly Γ fun i => (0 : M i)) (hκ : PolyU Γ κ) (hx : Poly Γ x)
    (hε : Poly Γ ε) (hb : Poly Γ b) : Poly Γ fun i => ofBits (κ i) (x i) (ε i) (b i) := by
  refine (latPoint_fin (g := fun i k => (Pair.places (κ i) (ε i))[k.1]?.elim 0 fun p => x i p.1)
    (z := fun i k => (Pair.places (κ i) (ε i))[k.1]?.elim 0 fun p => ((b i k).val * 2 ^ p.2 * ε i p.1 : ℕ))
    h0 (by poly) ?_).congr fun i =>
      (latticePoint_apply ..).trans (Finset.sum_congr rfl fun k _ => ?_)
  · poly
    exact PolyU.of_le var.snd hκ.un_succ.weaken⁺ fun p => le_of_places p.2.2
  · cases (Pair.places (κ i) (ε i))[k.1]? with
    | none => simp
    | some p => exact natCast_zsmul ..

end QL.Poly

namespace QL.Pair

open Matrix Module

/-- A bound for the height of the `x_t`, where `𝔯` has `b` bits. -/
@[expose] def adaptedHt (D b : ℕ) : ℕ := 400 * ((b + 1) * (D + 1))

theorem adaptedHt_mono {D b b' : ℕ} (h : b ≤ b') : adaptedHt D b ≤ adaptedHt D b' := by
  unfold adaptedHt
  gcongr

/-- A bound for the height of the basis of `𝔮`, where `𝔯` has `a` bits and `𝔮` has `b` bits. -/
@[expose] def lowerHt (a b : ℕ) : ℕ := min b (6 * (a + 1) * (a + 1))

section Sizes
variable {κ : Type} {V : κ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)] [∀ i, QCoord (V i)] [∀ i, Enc (V i)]
  [PCoord V] {i : κ} {D : ℕ} {r q : Submodule ℤ (V i)}

omit [PCoord V] in
private theorem leafCount_ofFn_rankBasis_le (rank : finrank ℤ r = D) :
    leafCount (List.ofFn (rankBasis D r)) ≤ leafCount r := by
  subst rank
  exact rankBasis_eq r ▸ Nat.le_add_left ..

private theorem Adaptable.coordHt (h : Adaptable D r q) :
    CoordHt (lowerHt (leafCount r) (leafCount q)) (Set.range (rankBasis D q)) := by
  have fg := h.fg.of_le h.le
  obtain rfl := h.finrank_lower
  have den := ((ZNear.of_two_le h.two h.le).zDen_le h.fg).trans (Nat.mul_le_mul_left _ (zDen_le_leafCount h.fg))
  have spans : q ≤ (Submodule.span ℚ (Set.range fun t => (2 : ℤ) • zBasis r t)).restrictScalars ℤ :=
    h.le.trans ((isBasis_zBasis h.fg).spannedLattice_eq.ge.trans (spannedLattice_le.2 fun t => by
      simpa [← Int.cast_smul_eq_zsmul ℚ] using Submodule.smul_mem _ (2⁻¹ : ℚ)
        (Submodule.subset_span (R := ℚ) (Set.mem_range_self (f := fun t => (2 : ℤ) • zBasis r t) t))))
  have entries := abs_zBasis_le_of_span (c := 1 + leafCount r) fg (den.trans_eq (pow_add ..).symm)
    (s := Set.range fun t => (2 : ℤ) • zBasis r t)
    (Set.range_subset_iff.2 fun t => h.two ⟨_, (isBasis_zBasis h.fg).mem t, rfl⟩) spans
    (Set.forall_mem_range.2 fun t j => by
      grw [map_zsmul, Pi.smul_apply, zsmul_eq_mul, abs_mul, abs_qcoord_zBasis_le, pow_add]
      norm_num)
  have dim := qdim_le_leafCount r
  rw [rankBasis_eq, lowerHt, min_def]
  split
  · exact coordHt_leafCount fg
  · exact coordHt_zBasis fg (den.trans ((pow_add ..).ge.trans (Nat.pow_le_pow_right two_pos (by nlinarith)))) fun j l =>
      (entries j l).trans (pow_le_pow_right₀ one_le_two (by nlinarith))

private theorem Adaptable.ht_relMat (h : Adaptable D r q) :
    Ht (D + (leafCount r + lowerHt (leafCount r) (leafCount q))) (relMat D r q) := by
  have rows := h.latPoint_relMat
  have height := h.coordHt
  obtain rfl := h.rank
  rw [rankBasis_eq] at rows
  exact ht_int.2 (abs_le_of_latPoint_zBasis h.fg (zDen_le_leafCount h.fg) ((funext rows).symm ▸ height :))

end Sizes

section Matrices
variable {ι : Type} [Enumeration ι] {D m n : ℕ}

/-- The matrices `x_t` as the rows of one matrix. -/
@[expose] def flat (x : Fin D → Matrix ι ι ℚ) : Matrix (Fin D) (ι × ι) ℚ := of fun t p => x t p.1 p.2

theorem ht_flat [Enc ι] (x : Fin D → Matrix ι ι ℚ) : Ht (leafCount (List.ofFn x)) (flat x) :=
  (HtOn.entries _).ht fun t p => ⟨_, List.mem_ofFn.2 ⟨t, rfl⟩, p.1, p.2, rfl⟩

theorem coordHt_flat {x : Fin D → Matrix ι ι ℚ} : CoordHt m (Set.range x) ↔ Ht m (flat x) :=
  coordHt_matrix.trans ⟨fun h => h.ht fun t p => ⟨_, ⟨t, rfl⟩, p.1, p.2, rfl⟩,
    fun h => HtOn.mono h fun _ ⟨_, ⟨t, e⟩, j, k, e'⟩ => ⟨t, (j, k), e' ▸ e ▸ rfl⟩⟩

/-- Integer combinations with coefficients of `n` bits. -/
theorem htOn_latPoint {x : Fin D → Matrix ι ι ℚ} (h : Ht m (flat x)) :
    HtOn (n + m + D) fun a => ∃ z : Fin D → ℤ, (∀ t, |z t| ≤ 2 ^ n) ∧ ∃ j k, a = latticePoint x z j k :=
  (coordHt_matrix.1 (coordHt_flat.2 h).combinations).mono fun _ ⟨z, hz, e⟩ => ⟨_, ⟨z, hz, rfl⟩, e⟩

theorem Adapted.ht_ofBits {r q : Submodule ℤ (Matrix ι ι ℚ)} {x : Fin D → Matrix ι ι ℚ} {ε : Fin D → ℕ} {κ : ℕ}
    (h : Adapted r q x ε) (hκ : 1 ≤ κ) (hn : n = κ * D - dimTwo r q) (ht : Ht m (flat x)) (b : F2.V n) :
    Ht (κ + m + D) (ofBits κ x ε b) := by
  refine (htOn_latPoint ht).ht fun j k => ⟨fun t => (bitsNum κ ε b t * ε t : ℕ), fun t => ?_, j, k, ?_⟩
  · have := (Nat.mul_le_mul_right (ε t) (h.bitsNum_lt hκ (hn.trans (h.length_places hκ).symm) b t).le).trans
      (Nat.div_mul_le_self ..)
    rw [Nat.abs_cast]
    exact_mod_cast this
  · simp only [ofBits_eq_sum, latticePoint_apply, natCast_zsmul]

/-- A family of small height has the size of a family of the same shape, up to the height. -/
private theorem leafCount_le_of_entry [Enc ι] {x : Fin D → Matrix ι ι ℚ} (y : Fin D → Matrix ι ι ℚ)
    (h : Ht m (flat x)) :
    leafCount x ≤ leafCount y * (leafCount (1 : ℚ) * (24 * m + 36) + 1) :=
  leafCount_fun_le_mul fun t =>
    (leafCount_le_of_shape (y t) fun j k => HtOn.leafCount_le h ⟨t, (j, k), rfl⟩).trans
      (by grw [card_mul_card_le (y t), mul_add_one, add_comm])

end Matrices

variable {κ : Type} {ι : κ → Type} [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] {i : κ} {D : ℕ}
  {r q : Submodule ℤ (Matrix (ι i) (ι i) ℚ)} (h : Adaptable D r q)
include h

private theorem Adaptable.bits_le : 15 * Smith.bits D (2 * D) ≤ 200 * ((leafCount r + 1) * (D + 1)) := by
  have := h.rank ▸ finrank_mul_self_le (V := fun i => Matrix (ι i) (ι i) ℚ) r
  have : (2 * D + 1) * (D + 2 * D + 1) ≤ 11 * (leafCount r + 1) := by nlinarith [Nat.le_mul_self D]
  unfold Smith.bits
  nlinarith [Nat.mul_le_mul_left (D + 1) this]

omit [∀ i, Enc.Injective (ι i)] in
private theorem Adaptable.ht_rankBasis : Ht (leafCount r) (flat (rankBasis D r)) :=
  (ht_flat _).mono (leafCount_ofFn_rankBasis_le (V := fun i => Matrix (ι i) (ι i) ℚ) h.rank)

theorem Adaptable.ht_adaptedBasis : Ht (adaptedHt D (leafCount r)) (flat (adaptedBasis D r q)) := by
  have basis := h.ht_rankBasis
  have rows := ht_int.1 (Smith.ht_right h.vol_relMat_le)
  refine Ht.mono ((htOn_latPoint basis).ht fun t p => ⟨_, rows t, p.1, p.2, rfl⟩) ?_
  unfold adaptedHt
  nlinarith [h.bits_le, Nat.zero_le (leafCount r * D)]

omit [∀ i, Enc.Injective (ι i)] in
theorem Adaptable.ht_spanGens (μ : ℕ) : Ht (adaptedHt D (leafCount r)) (flat (spanGens D μ r q)) := by
  obtain ⟨d, pos, le, tame⟩ := ht_iff.1 (h.ht_rankBasis.mono (show _ ≤ adaptedHt D (leafCount r) by
    unfold adaptedHt
    nlinarith [Nat.zero_le (leafCount r * D)]))
  refine ht_iff.2 ⟨d, pos, le, fun t p => ?_⟩
  rw [flat, of_apply, spanGens, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (List.filter _ (List.finRange D))[t.1]? with
  | none => exact .zero
  | some s => exact tame s p

end QL.Pair

namespace QL.Poly

open Pair

section
variable {Γ : Ctx} {V : Γ.ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)] [∀ i, QCoord (V i)]
  [∀ i, Enc (V i)] [PCoord V] {D : Γ.ι → ℕ} {r q : ∀ i, Submodule ℤ (V i)} (hD : PolyU Γ D) (hr : Poly Γ r)
include hD hr

private theorem rankBasis' (rank : ∀ i, Module.finrank ℤ (r i) = D i) : Poly Γ fun i => QL.rankBasis (D i) (r i) :=
  (hr.rankBasis (.fin hD)).resize (((PBd.const 4).mul hr.leafCount).of_le fun i => by
    rw [← rank i, rankBasis_eq]
    exact leafCount_zBasis_le _)

variable (hq : Poly Γ q) (h : ∀ i, Adaptable (D i) (r i) (q i))
  (lower : PBd Γ fun i => lowerHt (QL.leafCount (r i)) (QL.leafCount (q i)))
include hq h lower

omit [PCoord V] hq h in
private theorem bd_relMat :
    PBd Γ fun i => D i + (QL.leafCount (r i) + lowerHt (QL.leafCount (r i)) (QL.leafCount (q i))) :=
  hD.bd.add (hr.leafCount.add lower)

private theorem relMat : Poly Γ fun i => relMat (D i) (r i) (q i) := by
  have basis := rankBasis' hD hr fun i => (h i).rank
  have indices := basis.enum_of_fun
  have h0 := hr.zsub_zero
  have upper i : CoordHt (QL.leafCount (r i)) (Set.range (QL.rankBasis (D i) (r i))) := by
    rw [← (h i).rank, rankBasis_eq]
    exact coordHt_leafCount (h i).fg
  refine resize_small (basis.share fun basis => (hq.rankBasis (.fin hD)).weaken.share fun members => ?_)
    (.matrix indices indices (.int_abs_le_two_pow (bd_relMat hD hr lower))) fun i => ht_int.1 (h i).ht_relMat
  exact lam basis.enum_of_fun.weaken (intSolve_of_union h0.weaken⁺ (.qdim h0.weaken⁺) hD.weaken⁺ basis.weaken⁺
    ((members.weaken.app var).resize_small (Small.coords h0 (.qdim h0) lower lower).weaken⁺ fun p j =>
      ⟨(h _).coordHt.den_le _ ⟨_, rfl⟩ j, (h _).coordHt.abs_le _ ⟨_, rfl⟩ j⟩)
    (hr.leafCount.add lower).weaken⁺ fun p => (upper _).union ((h _).coordHt.mono (by simp)))

/-- After Definition 35.4: the Smith normal form is computed in polynomial time, … (`lower` follows from `hq`, as
`lowerHt a b ≤ b`; it lets a user give the better of two bounds.) -/
theorem smithOf : Poly Γ fun i => smithOf (D i) (r i) (q i) :=
  (relMat hD hr hq h lower).share fun matrix => (smith (.fin hD.weaken) matrix (.fin hD.weaken)
    ⟨_, (PBd.const 2).mul hD.bd.weaken, fun p => (h p.1).vol_relMat_le⟩
    ⟨_, (bd_relMat hD hr lower).weaken, fun p => (h p.1).ht_relMat⟩).congr fun _ => (run_smithTask _).symm

private theorem hnf_relMat : Poly Γ fun i => QL.hnf (Pair.relMat (D i) (r i) (q i)) :=
  (relMat hD hr hq h lower).share fun matrix => hnf (.fin hD.weaken) matrix

omit [∀ i, Enc (V i)] [PCoord V] hr hq lower in
/-- … the numbers `ε_t` are read from it, … -/
theorem adaptedEps (form : Poly Γ fun i => Pair.smithOf (D i) (r i) (q i)) :
    Poly Γ fun i => adaptedEps (D i) (r i) (q i) := by
  have indices := PolyEnum.fin hD
  have le_two i t : Pair.adaptedEps (D i) (r i) (q i) t ≤ 2 := by
    rcases (h i).adapted.eps t with e | e <;> omega
  refine resize_small ?_ (.pi indices (by size : Small Γ (fun _ => ℕ) fun _ e => e ≤ 2)) le_two
  poly [Pair.adaptedEps, epsFrom]

end

variable {Γ : Ctx} {ι : Γ.ι → Type} [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)]
  {D κ n μ : Γ.ι → ℕ}

theorem toBits {x : ∀ i, Fin (D i) → Matrix (ι i) (ι i) ℚ} {ε : ∀ i, Fin (D i) → ℕ} {X : ∀ i, Matrix (ι i) (ι i) ℚ}
    (h0 : Poly Γ fun i => (0 : Matrix (ι i) (ι i) ℚ)) (hκ : PolyU Γ κ) (hD : PolyU Γ D) (hx : Poly Γ x) (hε : Poly Γ ε)
    (low : Low Γ fun i => flat (x i)) (hn : PolyU Γ n) (hX : Poly Γ X ∧ Low Γ X) :
    Poly Γ fun i => toBits (κ i) (x i) (ε i) (n i) (X i) :=
  have ⟨_, hm, ht⟩ := low
  have ⟨_, hm', ht'⟩ := hX.2
  have coordinates := intSolve_of_union h0 (.qdim h0) hD hx hX.1 (hm.add hm') fun i => (coordHt_flat.2 (ht i)).union
    (coordHt_matrix.2 (HtOn.mono (ht' i) fun _ ⟨_, e, entry⟩ => e ▸ entry))
  coordinates.share fun held => coordBits hκ.weaken hε.weaken hn.weaken held

variable {r q : ∀ i, Submodule ℤ (Matrix (ι i) (ι i) ℚ)} (hD : PolyU Γ D) (hr : Poly Γ r) (hq : Poly Γ q)
  (h : ∀ i, Adaptable (D i) (r i) (q i)) (lower : PBd Γ fun i => lowerHt (QL.leafCount (r i)) (QL.leafCount (q i)))
include hD hr hq h lower

omit hq lower in
/-- … and so are the elements `x_t`. -/
theorem adaptedBasis (form : Poly Γ fun i => Pair.smithOf (D i) (r i) (q i)) :
    Poly Γ fun i => adaptedBasis (D i) (r i) (q i) := by
  have basis := rankBasis' hD hr fun i => (h i).rank
  have indices := basis.enum_of_fun
  have bits : PBd Γ fun i => 200 * ((QL.leafCount (r i) + 1) * (D i + 1)) := by poly
  have row : Poly (Γ.all fun i => Fin (D i)) fun p => (Pair.smithOf (D p.1) (r p.1) (q p.1)).2.2 p.2.1 :=
    (form.snd.snd.weaken.matrix_app var).resize_small
      (Small.pi indices (.int_abs_le_two_pow bits)).weaken fun p => ht_int.1
        ((Smith.ht_right (h p.1).vol_relMat_le).mono (h p.1).bits_le) p.2.1
  have h0 := hr.zsub_zero
  exact (basis.share fun basis => lam basis.enum_of_fun (latPoint_fin h0.weaken⁺
    basis.weaken (row.le Ctx.Le.refl.ext.all))).resize
    (PBd.of_le (by poly [adaptedHt]) fun i => leafCount_le_of_entry (QL.rankBasis (D i) (r i)) (h i).ht_adaptedBasis)

/-- The Hermite normal form is computed once, and so is the list of the chosen members of the basis. -/
theorem spanGens (hμ : PolyU Γ μ) : Poly Γ fun i => spanGens (D i) (μ i) (r i) (q i) := by
  have basis := rankBasis' hD hr fun i => (h i).rank
  have chosen : Poly Γ fun i => ((List.finRange (D i)).filter fun s =>
      QL.hnf (Pair.relMat (D i) (r i) (q i)) s s ≠ 1).map (QL.rankBasis (D i) (r i)) :=
    (hnf_relMat hD hr hq h lower).share fun form => basis.weaken.share fun basis => by poly
  exact chosen.share fun held => .lam (.fin hμ.weaken)
    (held.weaken.list_getD var.fin_val hr.zsub_zero.weaken⁺)

end QL.Poly
