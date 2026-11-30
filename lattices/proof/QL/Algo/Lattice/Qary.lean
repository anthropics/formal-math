/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Bases
public import QL.Data.ZModule.Subgroup
public import QL.Lattice.Euclid.Integer.Relations
import QL.Algo.Lattice.Data.Basis
public import PaperDefs.Common.Lattices

/-! # Lattices of relations and `q`-ary lattices: a basis in Hermite normal form, the dual -/

public section

namespace QL.Common

open Matrix Euclid

/-! ## The basis of a lattice of relations -/

section
variable {G : Type} [AddCommGroup G] [Finite G] {d : ℕ} (a : Fin d → G)

theorem hnfBasis_relations : IsHNF (hnfBasis d (relations a)) ∧ rowSpan (hnfBasis d (relations a)) = relations a :=
  hnfBasis_spec ((finrank_relations a).trans (Fintype.card_fin d))

theorem isBasis_relBasis : HasIndependentColumns (relBasis a) := by
  rw [isBasis_iff_det, relBasis, det_transpose, ← Int.cast_det, Int.cast_ne_zero]
  exact (hnfBasis_relations a).1.det_pos.ne'

theorem lat_relBasis : latticeOf (relBasis a) = relationLattice a := by
  rw [relationLattice, ← (hnfBasis_relations a).2, rowSpan, Submodule.map_span, ← Set.range_comp]
  exact congrArg (fun v => Submodule.span ℤ (Set.range v))
    (funext fun j => PiLp.ext fun i => by simp [relBasis])

theorem relBasis_entry {q : ℕ} [NeZero q] (killed : ∀ j, q • a j = 0) (i j) : ∃ z ≤ q, relBasis a i j = (z : ℕ) := by
  obtain ⟨h, e⟩ := hnfBasis_relations a
  have := h.entry_mem (Int.natCast_pos.2 (NeZero.pos q)) (e.symm ▸ smul_mem_relations killed) j i
  refine ⟨(hnfBasis d (relations a) j i).toNat, Int.toNat_le.2 this.2, ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg this.1]; rfl

end

/-! ## `q`-ary lattices -/

variable {n m q : ℕ} {A : Matrix (Fin n) (Fin m) (ZMod q)}

/-- `Λ_q(A) = Aᵀ ℤ^n + q ℤ^m` -/
@[expose] def qspan (A : Matrix (Fin n) (Fin m) (ZMod q)) : Submodule ℤ (EuclideanSpace ℝ (Fin m)) :=
  (Codes.preimage Aᵀ.mulVecLin.range.toAddSubgroup).map integerPoint

theorem mem_qspan {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ qspan A ↔ ∃ z : Fin m → ℤ, (∃ s, Aᵀ *ᵥ s = fun j => (z j : ZMod q)) ∧ ∀ j, x j = z j :=
  exists_congr fun _ => and_congr_right' (eq_comm.trans PiLp.ext_iff)

theorem sum_smul_col (A : Matrix (Fin n) (Fin m) (ZMod q)) (z : Fin m → ℤ) :
    ∑ j, z j • A.col j = A *ᵥ fun j => (z j : ZMod q) := by
  ext
  simp [mulVec, dotProduct, mul_comm]

theorem integerPoint_mem_qperp {z : Fin m → ℤ} : integerPoint z ∈ kernelLattice A ↔ A *ᵥ Lwe.residueOf q z = 0 :=
  sum_smul_col A z ▸ integerPoint_mem_relationLattice

theorem mem_qperp {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ kernelLattice A ↔ ∃ z : Fin m → ℤ, A *ᵥ (fun j => (z j : ZMod q)) = 0 ∧ ∀ j, x j = z j := by
  simp only [mem_relationLattice, sum_smul_col, PiLp.ext_iff, castPoint_apply, eq_intCast, eq_comm (a := x _)]

variable [NeZero q]

theorem kernelBasis_entry (A : Matrix (Fin n) (Fin m) (ZMod q)) (i j) : ∃ z ≤ q, kernelBasis A i j = (z : ℕ) :=
  relBasis_entry _ (fun _ => ZModModule.char_nsmul_eq_zero ..) i j

theorem rk_qperp (A : Matrix (Fin n) (Fin m) (ZMod q)) : latticeRank (kernelLattice A) = m :=
  (isFullRankLattice_relationLattice _).rk_eq_fin

/-- `Λ^⊥(A)^* = q⁻¹ Λ_q(A)` (P03 Section 19.1) -/
theorem mem_dual_qperp {w : EuclideanSpace ℝ (Fin m)} : w ∈ Euclid.dual (kernelLattice A) ↔ (q : ℝ) • w ∈ qspan A := by
  have pairing (s : Fin n → ZMod q) (j) : ∑ i, ZMod.toAddCircle (s i * A.col j i) = ZMod.toAddCircle ((Aᵀ *ᵥ s) j) := by
    simp [mulVec, dotProduct, mul_comm]
  rw [mem_dual_relationLattice, mem_qspan]
  refine ⟨fun ⟨χ, hχ⟩ => ?_, fun ⟨z, ⟨s, hs⟩, scaled⟩ => ?_⟩
  · obtain ⟨s, hs⟩ := exists_char_eq_sum χ
    choose z residue scaled using fun j => coe_eq_toAddCircle.1 ((hχ j).trans ((hs _).trans (pairing s j)))
    exact ⟨z, ⟨s, (funext residue).symm⟩, scaled⟩
  · refine ⟨ZMod.toAddCircle.comp (.mk' (· ⬝ᵥ s) (add_dotProduct · · s)), fun j => ?_⟩
    exact coe_eq_toAddCircle.2 ⟨z j, (congrFun hs j).symm, scaled j⟩

open scoped Pointwise in
/-- `Λ_q(A)^* = q⁻¹ Λ^⊥(A)` -/
theorem mem_dual_qspan {w : EuclideanSpace ℝ (Fin m)} : w ∈ Euclid.dual (qspan A) ↔ (q : ℝ) • w ∈ kernelLattice A := by
  have hq : (q : ℝ) ≠ 0 := NeZero.ne _
  have scaled : qspan A = (q : ℝ) • Euclid.dual (kernelLattice A) :=
    Submodule.ext fun x => by rw [mem_smul_iff hq, mem_dual_qperp, smul_inv_smul₀ hq]
  rw [scaled, dual_smul hq, (isLat_relationLattice _).dual_dual, mem_smul_iff (inv_ne_zero hq), inv_inv]

end QL.Common

namespace QL.Poly

open Common Matrix

variable {Γ : Ctx} {d q : Γ.ι → ℕ}

/-- The relations among elements of a product of cyclic groups. -/
@[poly] theorem relations_pi {ι : Γ.ι → Type} [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)]
    {o : ∀ i, ι i → ℕ} {a : ∀ i, Fin (d i) → ∀ μ, ZMod (o i μ)} (ho : Poly Γ o) (ha : Poly Γ a) :
    Poly Γ fun i => relations (a i) := by
  have moduli := ho.enum_of_fun
  have count := moduli.enumCard
  have places := ha.enum_of_fun
  have preimage : Poly Γ fun i => (QL.rowSpan (Matrix.diagonal fun μ => (o i (Enumeration.equiv _ μ) : ℤ))).comap
      (of fun μ j => (a i j (Enumeration.equiv _ μ)).cast).mulVecLin := by poly
  refine preimage.congr fun i => Submodule.ext fun z => ?_
  have entry (μ) : (∑ j, z j • a i j) (Enumeration.equiv _ μ) =
      ((of fun μ j => (a i j (Enumeration.equiv _ μ)).cast).mulVecLin z μ : ℤ) := by
    simp [Matrix.mulVec, _root_.dotProduct, mul_comm]
  simp only [Euclid.mem_relations, Submodule.mem_comap, Matrix.mem_span_row, funext_iff, vecMul_diagonal]
  rw [(Enumeration.equiv _).surjective.forall]
  simp only [entry, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_iff_exists_eq_mul_left, Classical.skolem]
  simp only [eq_comm]

@[poly] theorem relBasis_of_relations {G : Γ.ι → Type} [∀ i, AddCommGroup (G i)] {a : ∀ i, Fin (d i) → G i}
    (hd : PolyEnum Γ fun i => Fin (d i)) (relations : Poly Γ fun i => relations (a i)) :
    Poly Γ fun i => relBasis (a i) := by poly [Common.relBasis]

theorem kernelBasis {n : Γ.ι → ℕ} {A : ∀ i, Matrix (Fin (n i)) (Fin (d i)) (ZMod (q i))}
    (hd : PolyEnum Γ fun i => Fin (d i)) (hq : Poly Γ q) (hA : Poly Γ A) : Poly Γ fun i => kernelBasis (A i) := by
  have hn := hA.enum_of_matrix
  exact relBasis_of_relations hd (relations_pi (o := fun i _ => q i) (by poly) (by poly [col]))

end QL.Poly
