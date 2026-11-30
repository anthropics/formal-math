/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Four.Groups.Circuit
public import QLStatement.P01.Text.Five.SharpCircuits
public import QL.P01.Ball.Long
public import QL.P01.Four.Groups.Steps
import QL.P01.Sharp.Circuit.Bridge
import QL.P01.Adjoint.Decomposition.Split
import QL.Data.Height.Integer
import QL.Quantum.Staged.Long.CTrial
import QL.Quantum.Staged.Long.Held

/-! # List decoding up to distances `1 - τ` and `1` (Proposition 38.1) -/

public section

namespace QL.Sharp

open Matrix QL.Pair QL.Four QL.Ball QL.Decoder QL.Network
open scoped Pointwise

/-! ## The decomposition circuit for the pair `J ⊆ J♯` (proof of Proposition 38.1) -/

section
variable {r : ℕ} {R : ℚ} {G W : Matrix (Fin r) (Fin r) ℤ}

/-- An integral form and a full-rank set in the dual lattice of Gram-Schmidt norm at most `√R`, `R ≥ 1`. -/
structure UnitsData (R : ℚ) (G W : Matrix (Fin r) (Fin r) ℤ) : Prop where
  pos : 1 ≤ r
  one_le : 1 ≤ R
  form : Matrix.PosDef G
  short : Decoder.IsGsDual G W R

namespace UnitsData

variable (h : UnitsData R G W)
include h

private theorem pair : IsPair (ratM G) ℤ^r (dualLat G) :=
  have : Nonempty (Fin r) := ⟨⟨0, h.pos⟩⟩
  isPair_dualLat h.form

theorem validSplit : (unitsQuery R G W).ValidSplit :=
  have := h.pair.latL
  have ring : (unitsQuery R G W).ring = nn (dualLat G) ℤ^r := rr_nil
  have rank := (finrank_nn (L := dualLat G) (N := ℤ^r)).trans (congrArg (· ^ 2) (Fintype.card_fin r))
  have frame := h.short.isFrame h.form
  have pos := one_pos.trans_le h.one_le
  have radius : ((R ^ 2 : ℚ) : ℝ) / R = R := by simp [sq, pos.ne']
  { params :=
      { one_le_r := h.pos, one_le_D := Nat.one_le_pow _ _ h.pos, D_le := le_rfl
        len_le := Nat.mul_pos four_pos (Nat.pow_pos h.pos), mem := nofun, R₁_pos := pos
        one_le_R := one_le_pow₀ h.one_le }
    pair := h.pair
    endStr := nofun
    rank := ring ▸ rank
    length := rfl
    chain := (isChain_zero_iff (rr_mul_rr h.pair.le)).2 (congrArg ((2 : ℤ) • ·) ring.symm)
    dim := nofun
    index := ring ▸ (relIndex_two_smul (Submodule.IsLattice.fg (A := ℚ))).trans (congrArg _ rank)
    frame
    frame' := radius.symm ▸ frame
    basis := Sieve.isBasis_dualRows_one h.form
    basis' := isBasis_one
    zero := rfl
    single := nofun }

/-- `dim 𝔯/𝔠̃ ≤ 2 k r` if the rank of the Gram matrix modulo `2` is at most `k`. -/
theorem dimTwo_le {k : ℕ} (hk : rankTwo G ≤ k) :
    dimTwo (unitsQuery R G W).ring (ctilde (unitsQuery R G W).ring) ≤ 2 * k * r := by
  have e := dimTwo_ctilde_nil h.pair
  rw [kZero, dimTwo_dualLat h.form, Fintype.card_fin] at e
  exact e.trans_le ((Nat.mul_le_mul hk (Nat.sub_le ..)).trans_eq (by ring))

/-- Theorem 37.14 applies. -/
theorem validTwo {k : ℕ} (one_le : 1 ≤ k) (le : k ≤ r) (rank : rankTwo G ≤ k) : (unitsQuery R G W).ValidTwo k :=
  ⟨h.validSplit, one_le, le, h.dimTwo_le rank⟩

/-- Proof of Proposition 38.1: every output consists of pairwise orthogonal unimodular summands of `J`, and with
probability at least `3/4` it consists of all the indecomposable ones. -/
theorem spec [Extra] [Extra.Had] [Sixteenth] [Sixteenth.Ok] {β k : ℕ} (valid : (unitsQuery R G W).ValidTwo k)
    (bits : (unitsQuery R G W).Bits β) :
    ∃ μ, (unitsTrial β k (unitsQuery R G W)).HasLaw μ ∧ (∀ l ∈ μ.support, Sieve.UnitsOk G l) ∧
      3 / 4 ≤ μ.prob {l | Sieve.UnitsAll G l} := by
  obtain ⟨K, law, splits⟩ := valid.splits bits
  refine ⟨(K.map spans).map (List.map toInt), (PMF.map_comp ..).symm ▸ law.map _, fun _ out => ?_, ?_⟩
  · obtain ⟨l, drawn, rfl⟩ := (PMF.mem_support_map_iff ..).1 out
    obtain ⟨split, summands⟩ := splits.ok l drawn
    exact unitsOk_map_toInt h.form summands (split.ne_bot h.pair)
  · exact splits.all.trans (le_of_le_of_eq
      (PMF.pr_mono _ fun _ ho => by exact unitsAll_map_toInt h.form ((splitAll_nil h.pair).1 ho)) (PMF.pr_map ..).symm)

/-- The executions on the input that is held. -/
theorem hasLaw_unitsRuns [Extra] [Sixteenth] {β k K : ℕ} {μ} (law : (unitsTrial β k (unitsQuery R G W)).HasLaw μ) :
    (unitsRuns R β k K G W).HasLaw (pooled K μ) :=
  .knowing (h.validSplit.toValid.query_given.symm ▸ law.executions)

end UnitsData

/-! ### Bit lengths -/

/-- The bits of a lattice between `m ℤ^D` and `d⁻¹ ℤ^D`. -/
private theorem leafCount_lattice {V : Type} [AddCommGroup V] [Module ℚ V] [QCoord V] [Enc V] [PCoord fun _ : Unit => V]
    {X : Submodule ℤ V} (hX : X.FG) {d m n z D : ℕ} (pos : 0 < d) (hd : d ≤ 2 ^ n) (m0 : 0 < m) (hm : m ≤ 2 ^ n)
    (int : ∀ x ∈ X, ∀ j, ∃ z : ℤ, d * qcoord x j = z) (mem : ∀ y, (m : ℚ) • qcoord.symm (ratV y) ∈ X)
    (zero : leafCount (0 : V) ≤ z) (dim : QCoord.dim V = D) : leafCount X ≤ z + (D * (z + D * (6 * n + 8)) + 1) := by
  have entry (j l) : |qcoord (zBasis X j) l| ≤ 2 ^ n := by
    refine (abs_zBasis_le_of_mul_mem hX m0 (fun v integral => ?_) j l).trans (mod_cast hm)
    choose y hy using integral
    rw [← qcoord.symm_apply_apply v, funext hy, ← Nat.cast_smul_eq_nsmul ℚ]
    exact mem y
  have key (j l) : leafCount (qcoord (zBasis X j) l) ≤ 6 * n + 8 :=
    (leafCount_rat_le_of_le ((den_qcoord_le hX ((isBasis_zBasis hX).mem j) l).trans
      ((Nat.le_of_dvd pos (zDen_dvd hX int)).trans hd)) (entry j l)).trans_eq (by ring)
  have vector j : leafCount (zBasis X j) ≤ z + D * (6 * n + 8) :=
    (PCoord.le_vals (V := fun _ : Unit => V) () 0 _).trans (Nat.add_le_add zero
      ((Finset.sum_le_card_nsmul _ _ _ fun l _ => key j l).trans_eq (by simp [dim])))
  exact Nat.add_le_add zero ((leafCount_le_mul (u := List.ofFn (zBasis X)) (List.forall_mem_ofFn_iff.2 vector)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (List.length_ofFn.trans_le ((finrank_le_qdim _).trans_eq dim))) 1))

section
variable {β : ℕ} (hG : Matrix.PosDef G) (bG : leafCount G ≤ β)
include bG

private theorem leafCount_le_of_entries {A : Matrix (Fin r) (Fin r) ℚ} {b : ℕ} (h : ∀ j k, leafCount (A j k) ≤ b) :
    leafCount A ≤ β + r * (r * b) := by
  have card : (Enumeration.list : List (Fin r)).length = r := Enumeration.card_fin r
  have row j : leafCount (A j) ≤ leafCount (G j) + r * b := by
    simpa [card] using leafCount_fun_le_add (G j) (g := A j) (c := fun _ => b) fun k =>
      (h j k).trans (Nat.le_add_left ..)
  exact (leafCount_fun_le_add (δ := fun _ => Fin r → ℤ) G row).trans (Nat.add_le_add bG (by simp [card]))

include hG

private theorem exists_den : ∃ d : ℕ, 0 < d ∧ d ≤ 2 ^ β ∧ ∀ y ∈ dualLat G, (d : ℚ) • y ∈ ℤ^r := by
  obtain ⟨d, pos, hd, h⟩ := ht_rat.1 ((IntMatrix.ht_inv G).mono bG)
  choose Z hZ using fun j k => (h j k).1
  refine ⟨d, pos, hd, fun y hy => ?_⟩
  obtain ⟨n, rfl⟩ := (mem_dualLat hG).1 hy
  rw [← smul_mulVec, show (d : ℚ) • (ratM G)⁻¹ = ratM (of Z) from Matrix.ext hZ]
  exact map_mulVec_mem_std _ (ratV_mem_std n)

/-- A lattice between `J` and `J♯`. -/
private theorem leafCount_le_of_between {X : Submodule ℤ (Fin r → ℚ)} (lo : ℤ^r ≤ X)
    (hi : X ≤ dualLat G) :
    leafCount X ≤ 20 * ((r + 1) ^ 2 * (β + 1)) := by
  obtain ⟨d, pos, hd, den⟩ := exists_den hG bG
  have lat := isLattice_sharp (L := ℤ^r) (S := ratM G) hG.map_intCast
  have zero : leafCount (0 : Fin r → ℚ) ≤ β + r * 5 := by
    have := leafCount_fun_le (0 : Fin r → ℚ) (b := 5) fun _ => (leafCount_intCast 0).le
    have := (leafCount_enum_le (δ := fun _ => Fin r → ℤ) G).trans bG
    rw [Enumeration.card_fin] at *
    omega
  refine (leafCount_lattice (D := r) (.of_le (Submodule.IsLattice.fg (A := ℚ)) hi) pos hd one_pos Nat.one_le_two_pow
    (fun _ hx _ => den _ (hi hx) _) (fun y => lo fun _ => ⟨y _, one_mul _⟩) zero (by simp [QCoord.dim])).trans ?_
  ring_nf; omega

omit bG in
private theorem two_nn_eq_span : (2 : ℤ) • nn (dualLat G) ℤ^r =
    .span ℤ (Set.range fun p : Fin r × Fin r => ratM (single p.1 p.2 2 * G)) := by
  have smul (c : ℤ) (Z : Matrix (Fin r) (Fin r) ℤ) : c • ratM (Z * G) = ratM ((c • Z) * G) := by
    rw [Matrix.smul_mul]
    ext
    rw [Matrix.smul_apply, zsmul_eq_mul]
    exact (Int.cast_mul ..).symm
  refine le_antisymm ?_ (Submodule.span_le.2 (Set.forall_mem_range.2 fun p => ⟨ratM (single p.1 p.2 1 * G),
    Sieve.ratM_mem_nn.2 ((Sieve.mem_nn hG).2 ⟨_, rfl⟩), (smul ..).trans (by simp [-zsmul_eq_mul])⟩))
  rintro _ ⟨Y, hY, rfl⟩
  obtain ⟨X, hX, rfl⟩ := Sieve.nn_sharp_std.le hY
  obtain ⟨Z, rfl⟩ := (Sieve.mem_nn hG).1 hX
  refine mem_span_iff_latticePoint.2 ⟨fun p => Z p.1 p.2, ?_⟩
  ext a b
  simp [latticePoint_apply, Matrix.sum_apply, mul_apply, single_apply, Fintype.sum_prod_type, ite_and, -zsmul_eq_mul]
  simp [Finset.mul_sum, mul_left_comm]

/-- A lattice between `2 𝔫` and `𝔫`. -/
private theorem leafCount_le_of_between_nn {X : Submodule ℤ (Matrix (Fin r) (Fin r) ℚ)}
    (lo : (2 : ℤ) • nn (dualLat G) ℤ^r ≤ X) (hi : X ≤ nn (dualLat G) ℤ^r) :
    leafCount X ≤ 20 * ((r + 1) ^ 4 * (β + 1)) := by
  obtain ⟨d, pos, hd, den⟩ := exists_den hG bG
  have lat := isLattice_sharp (L := ℤ^r) (S := ratM G) hG.map_intCast
  refine (leafCount_lattice (n := β + 1) (D := r * r) (.of_le (Submodule.IsLattice.fg (A := ℚ)) hi) one_pos
    Nat.one_le_two_pow (Nat.mul_pos two_pos pos) (pow_succ' 2 β ▸ Nat.mul_le_mul_left 2 hd) (fun x hx _ => ?_)
    (fun y => lo ⟨(d : ℚ) • qcoord.symm (ratV y), fun x hx => ?_, by simp [mul_smul, two_smul]⟩)
    (leafCount_le_of_entries bG (b := 5) fun _ _ => (leafCount_intCast 0).le) (by simp [QCoord.dim])).trans ?_
  · obtain ⟨Z, rfl⟩ := exists_int_of_mulVec_mem_std (nn_mono std_le_sharp le_rfl (hi hx))
    exact ⟨Z _ _, one_mul _⟩
  · rw [smul_mulVec, ← mulVec_smul]
    exact map_mulVec_mem_std (of fun _ _ => y _) (den _ hx)
  · ring_nf; omega

end

derive_poly unary unitsBits

/-- The whole input, with the Hermite forms of the lattices, is short. -/
private theorem size_input {β : ℕ} (hr : r ≤ β) (hG : Matrix.PosDef G) (h : leafCount (G, W) ≤ β) :
    let q := unitsQuery R G W
    leafCount (q.S, q.b, q.b', q.Ω, q.v, q.v') ≤ unitsBits r β ∧ q.input.size ≤ 2 * unitsBits r β := by
  obtain ⟨bG, bW⟩ : leafCount G ≤ β ∧ leafCount W ≤ β := ⟨(Nat.le_add_right ..).trans h, (Nat.le_add_left ..).trans h⟩
  have dual {X : Matrix (Fin r) (Fin r) ℤ} (hX : Ht β (ratM X)) :
      leafCount (dualRows G X) ≤ β + r * (r * (18 * β + 8)) :=
    have rows := (hX.mul' ((IntMatrix.ht_inv G).mono bG).transpose).mono (m' := 3 * β) (by omega)
    leafCount_le_of_entries bG (A := of (dualRows G X)) fun j k => (congrArg leafCount (dotProduct_comm ..)).trans_le
      ((leafCount_rat_le_of_le (rows.den_le j k) (rows.abs_le j k)).trans_eq (by ring))
  have bv := dual (.intCast fun j k => abs_le_of_leafCount ((leafCount_entry_le W j k).trans bW))
  have bb := dual (X := 1) (.intCast fun j k => le_trans (by rw [one_apply]; split <;> simp) (one_le_pow₀ one_le_two))
  have bb' := leafCount_le_of_entries bG (A := 1) (b := 8) fun j k =>
    leafCount_rat_le_of_le (j := 0) (k := 0) (by rw [one_apply]; split <;> simp) (by rw [one_apply]; split <;> simp)
  have bS := leafCount_le_of_entries bG (A := ratM G) (b := β + 3) fun j k =>
    (leafCount_intCast _).trans_le (Nat.add_le_add_right ((leafCount_entry_le G j k).trans bG) 3)
  have bL := leafCount_le_of_between hG bG std_le_sharp le_rfl
  have bN := leafCount_le_of_between hG bG le_rfl std_le_sharp
  have bn := leafCount_le_of_between_nn hG bG le_rfl (Submodule.smul_le_self_of_tower _ _)
  refine ⟨(?_ : leafCount (ratM G) +
    (leafCount (dualRows (κ := Fin r) G 1) + (leafCount (1 : Matrix (Fin r) (Fin r) ℚ) + (1 +
    (leafCount (dualRows G W) + leafCount (dualRows G W))))) ≤ _), (?_ : leafCount (ratM G) + (leafCount (dualLat G) +
    (leafCount ℤ^r +
      (1 + (leafCount ((2 : ℤ) • nn (dualLat G) ℤ^r) + 1 + (leafCount (dualRows G W) +
    (leafCount (dualRows G W) + (leafCount (dualRows (κ := Fin r) G 1) +
      leafCount (1 : Matrix (Fin r) (Fin r) ℚ)))))))) ≤ _)⟩ <;> unfold unitsBits
  · grw [bS, bb, bb', bv]
    ring_nf; omega
  · grw [bS, bL, bN, bn, bv, bb, bb']
    ring_nf; omega

theorem bits_unitsQuery {β : ℕ} (hr : r ≤ β) (hG : Matrix.PosDef G) (h : leafCount (G, W) ≤ β) (hR : leafCount R ≤ β) :
    (unitsQuery R G W).Bits (unitsBits r β) ∧ (unitsQuery R G W).input.size ≤ 2 * unitsBits r β := by
  have bR := leafCount_rat_mul_lt R R
  have le : β + 1 ≤ (r + 1) ^ 4 * (β + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨⟨hr.trans ?_, hR.trans ?_, (congrArg leafCount (sq R)).trans_le ?_, (size_input (R := R) hr hG h).1⟩,
    (size_input hr hG h).2⟩ <;> unfold unitsBits <;> omega

/-! ### Time -/

section
variable {Γ : Ctx} {r : Γ.ι → ℕ} {R : Γ.ι → ℚ} {G W : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ} (hr : PolyU Γ r)
  (hG : Poly Γ G) (form : ∀ i, Matrix.PosDef (G i))
include hr hG form

/-- The input; the inverse of the Gram matrix and the full-rank set are computed once. -/
private theorem poly_given (hW : Poly Γ W) : Poly Γ fun i => (unitsQuery (R i) (G i) (W i)).given := by
  have e := PolyEnum.fin hr
  have generators : Poly Γ fun i (p : Fin (r i) × Fin (r i)) => ratM (single p.1 p.2 2 * G i) :=
    .lam (e.prod e) ((Poly.const 1).matrix_mul e.weaken
      (.matrix_single e.weaken e.weaken Poly.var.fst Poly.var.snd (.const 2) (.const 0)) hG.weaken).matrix_intCast
  have chain := ((Poly.zspan_range (.matrix_zero e e (.const 0)) generators).congr
    fun i => (two_nn_eq_span (form i)).symm).resize
      ((by poly : PBd Γ fun i => 20 * ((r i + 1) ^ 4 * (leafCount (G i) + 1))).of_le
        fun i => leafCount_le_of_between_nn (form i) le_rfl le_rfl (Submodule.smul_le_self_of_tower _ _))
  have rational : Poly Γ fun i => ratM (G i) := hG.matrix_map Poly.var.rat_intCast
  have units : Poly Γ fun i => (1 : Matrix (Fin (r i)) (Fin (r i)) ℚ).row :=
    (Poly.matrix_one (.const 1) hG.enum_of_matrix).rows
  have one : Poly Γ fun i => (1 : Matrix (Fin (r i)) (Fin (r i)) ℤ) := .matrix_one (.const 1) hG.enum_of_matrix
  refine rational.matrix_inv.share fun inverse => (poly_dualRows_of_inv inverse hW.weaken).share fun rows => ?_
  have basis := poly_dualRows_of_inv inverse one.weaken
  exact (rational.weaken.weaken.mk (basis.weaken.mk (units.weaken.weaken.mk ((Poly.nil (α := fun _ => Unit)).mk
    ((Poly.cons chain.zgen_list .nil).weaken.weaken.mk (rows.mk rows)))))).of_enc fun _ => rfl

end

/-- The decomposition circuit is uniform, of size at most `𝖲_k(r, R) poly(β)`; so are polynomially many executions. -/
theorem ctrial_unitsRuns [Extra] [Extra.Had] [Sixteenth] [Sixteenth.Ok] {Q : QCtx} (hQ : Q.Fine)
    {r β k K : Q.par.ι → ℕ} {R : Q.par.ι → ℚ} (hr : PolyU Q.par r) (hβ : PolyU Q.par β) (hk : PolyU Q.par k)
    (hK : PolyU Q.par K) (hR : Poly Q.par R) (pars : ∀ i, 1 ≤ k i ∧ k i ≤ r i ∧ 1 ≤ R i)
    {J χ : ∀ j, Matrix (Fin (r (Q.π j))) (Fin (r (Q.π j))) ℤ} (hJ : Poly Q.all J) (hχ : Poly Q.all χ)
    (h : ∀ j, UnitsData (R (Q.π j)) (J j) (χ j)) (rank : ∀ j, rankTwo (J j) ≤ k (Q.π j))
    (bits : ∀ j, (unitsQuery (R (Q.π j)) (J j) (χ j)).Bits (β (Q.π j)) ∧
      (unitsQuery (R (Q.π j)) (J j) (χ j)).input.size ≤ 2 * β (Q.π j)) :
    CTrial Q (fun i => ⌊szK (k i) (r i) (R i ^ 2)⌋₊) (fun _ => 0)
      fun j => unitsRuns (R (Q.π j)) (β (Q.π j)) (k (Q.π j)) (K (Q.π j)) (J j) (χ j) := by
  have pos i : 1 ≤ r i := (pars i).1.trans (pars i).2.1
  have valid j := (h j).validTwo (pars _).1 (pars _).2.1 (rank j)
  have same j := (valid j).toValid.query_given
  have size j := (bits j).2
  have input := (poly_given (R := fun j => R (Q.π j)) (hQ.ok.poly hr) hJ (fun j => (h j).form) hχ).resize
    (((PBd.const 2).mul (hQ.ok.pbd hβ.bd)).of_le fun j => (GenQuery.leafCount_given_le_input _).trans (size j))
  let q j := unitsQuery (R (Q.π j)) (J j) (χ j)
  refine .knowing_share hQ input fun small held => ?_
  have fine := hQ.ext small
  obtain ⟨hL, hN, chain⟩ := GenInput.poly_lattices held fun p => (same p.1).symm ▸ (valid p.1).toValid
  simp only [same] at hL hN chain ⊢
  have room := (PBd.const 2).mul (fine.ok.pbd hβ.bd)
  obtain ⟨circuit, ⟨p, hp, le⟩, -⟩ := decomposition_circuit (Q := Q.ext _ _)
    (P := fun i => ⟨r i ^ 2, r i ^ 2, [], R i, R i ^ 2⟩) (q := fun p => q p.1)
    { fine
      rank := hr
      bound := hβ
      par := by poly
      params i :=
        { one_le_r := pos i
          one_le_D := Nat.one_le_pow _ _ (pos i)
          D_le := le_rfl
          len_le := Nat.mul_pos four_pos (Nat.pow_pos (pos i))
          mem := nofun
          R₁_pos := one_pos.trans_le (pars i).2.2
          one_le_R := one_le_pow₀ (pars i).2.2 }
      data := GenInput.poly_data held
      L := hL.resize (room.of_le fun p => (GenQuery.lattices_le_input _).1.trans (size p.1))
      N := hN.resize (room.of_le fun p => (GenQuery.lattices_le_input _).2.1.trans (size p.1))
      chain := chain.resize (room.of_le fun p => (GenQuery.lattices_le_input _).2.2.trans (size p.1))
      valid p := (valid p.1).toValid
      bits p := (bits p.1).1 }
    hk (fun _ => rfl) (fun i => ⟨(pars i).1, (pars i).2.1⟩) (valid ·.1)
  have sized := CTrial.absorb (Q := Q.ext _ _) (N' := fun i => ⌊szK (k i) (r i) (R i ^ 2)⌋₊) circuit hp fun i => by
    exact_mod_cast (le i).trans (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (Nat.cast_nonneg _))
  let T j := (q j).decompositionTrial (β (Q.π j)) (k (Q.π j))
  have ok j l (occurs : (T j).Occurs l) :=
    have ⟨_, has, splits⟩ := (valid j).splits (bits j).1
    splits.ok _ ((PMF.mem_support_map_iff ..).2 ⟨l, has.mem_support.2 occurs, rfl⟩)
  have hr' := fine.ok.poly hr
  refine .executions (sized.map (.resize_small ?_ (Small.unitsOk hJ.weaken (fun p => (h p.1).form) hr').weaken
    fun p => ?_)) hK
  · exact Poly.list_map (f := fun _ => toInt) (by poly [spans])
      (poly_toInt hr'.weaken⁺ .var fun p => (ok _ _ p.1.2.2).2.le _ p.2.2)
  · obtain ⟨split, summands⟩ := ok _ _ p.2.2
    exact unitsOk_map_toInt (h _).form summands (split.ne_bot (h _).pair)

end

/-! ## The decoders -/

section
variable {m : ℕ}

/-- The parameters `m`, `k`, `β`, `R₁²` and the input of Proposition 38.1. -/
structure Input (β k : ℕ) (Rsq : ℚ) (G W : Matrix (Fin m) (Fin m) ℤ) (t : Fin m → ℚ) : Prop
    extends Data β Rsq G W t where
  k_pos : 1 ≤ k
  rank : rankTwo G ≤ k - 1

/-- `⌊𝖲_k'(m + 1, R)⌋` -/
@[expose] noncomputable def szNext (k m : ℕ) (R : ℚ) : ℕ := ⌊Four.szK (kNext k m) (m + 1) (R ^ 2)⌋₊

variable {β k : ℕ} {τ Rsq : ℚ} {G W : Matrix (Fin m) (Fin m) ℤ} {t : Fin m → ℚ}

theorem one_le_radius (hτ : Slack β τ) : 1 ≤ radius τ Rsq :=
  (one_le_one_div hτ.pos (by linarith [hτ.le])).trans (le_max_right ..)

/-- The circuits have `r = m + 1 ≤ 2 m` and `k' ≤ k + 1 ≤ 2 k`, as Lemma 37.15 (a) requires. -/
theorem costTwo_szNext {p : ℕ} {R : ℚ} {x : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hR : 1 ≤ R) (h : x ≤ p * szNext k m R) :
    CostTwo 2 m k R p x :=
  ⟨kNext k m, m + 1, R ^ 2, le_min k.succ_pos m.succ_pos, min_le_right .., (min_le_left ..).trans (by omega), by omega,
    one_le_pow₀ hR, by rw [Rat.cast_pow, Real.sqrt_sq (by positivity)],
    h.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by unfold Four.szK; positivity)) p.cast_nonneg)⟩

private theorem leafCount_radius_le (hτ : Slack β τ) (hR : leafCount Rsq ≤ β) :
    leafCount (radius τ Rsq) ≤ 6 * β + 8 := by
  have := leafCount_one_div_le τ
  have := hτ.bits
  rw [radius, max_def]
  split <;> omega

namespace Input

variable (h : Input β k Rsq G W t)
include h

theorem shifts (i : ℕ) : Input (oneBits m β) k Rsq G W (t + shifts G i) :=
  { h with toData := h.toData.shifts i }

variable (hτ : Slack β τ) {j : ℕ}
include hτ

/-- The full-rank set `χ₀, χ'₁, …, χ'_m` in `J_j♯` has Gram-Schmidt norm at most `R^(1/2)`. -/
theorem unitsData : UnitsData (radius τ Rsq) ((choice (listDen m τ Rsq) τ G W t).gram G W j)
    ((choice (listDen m τ Rsq) τ G W t).dual G W j) := by
  have good := good_listDen t h.form h.short hτ.pos hτ.le
  have h₁ : 1 / τ ≤ radius τ Rsq := le_max_right ..
  refine ⟨m.succ_pos, one_le_radius hτ, good.isForm j h.form, ?_, fun i => ?_⟩
  · simp [Choice.dual, det_border_zero, h.short.det_ne, good.det_ne]
  · rw [Choice.gram, Choice.dual, gsSq_glue (good.glue j h.form), gram_sublattice good.det_ne]
    exact i.cases ((one_div_le_one_div_of_le hτ.pos (Choice.slack_mem ..).1).trans h₁) fun i =>
      (h.short.short i).trans (le_max_left ..)

omit hτ in
/-- The rank modulo `2` of the Gram matrix of `J_j` is at most `k'`. -/
theorem rankTwo_gram_le {q : ℕ} : rankTwo ((choice q τ G W t).gram G W j) ≤ kNext k m :=
  le_min ((rankTwo_border_le ..).trans
    (by have := (rankTwo_conj_le (choice q τ G W t).B G).trans h.rank; have := h.k_pos; omega))
    ((rankTwo_le_card _).trans_eq (Fintype.card_fin _))

theorem bits_query (hj : j < listDen m τ Rsq) :
    let q := unitsQuery (radius τ Rsq) ((choice (listDen m τ Rsq) τ G W t).gram G W j)
      ((choice (listDen m τ Rsq) τ G W t).dual G W j)
    q.Bits (unitsBits (m + 1) (instBits m β)) ∧ q.input.size ≤ 2 * unitsBits (m + 1) (instBits m β) := by
  have := le_instBits m β
  refine bits_unitsQuery ?_ (h.unitsData hτ).form (h.leafCount_lattice_le hτ hj) ?_
  · linarith [h.le]
  · linarith [leafCount_radius_le hτ h.bits_R]

/-- The output of the circuit of Proposition 38.1 (a). -/
private theorem listing [Extra] [Extra.Had] [Sixteenth] [Sixteenth.Ok] {ε : ℚ} (hε : 0 < ε) :
    Listing (listDecoder β k ε τ Rsq G W t) (errors G (1 - τ) t) ε := by
  refine listing_listTrial h.form h.short hτ.pos hτ.le hε (μ := fun J χ =>
    (unitsTrial (unitsBits (m + 1) (instBits m β)) (kNext k m) (unitsQuery (radius τ Rsq) J χ)).law) fun j hj => ?_
  have data := h.unitsData hτ (j := j)
  obtain ⟨_, law, summands⟩ := data.spec
    (data.validTwo (le_min k.succ_pos m.succ_pos) (min_le_right ..) h.rankTwo_gram_le) (h.bits_query hτ hj).1
  exact ⟨fun _ => data.hasLaw_unitsRuns law.law, law.law_eq ▸ summands⟩

end Input

end

variable {Q : QCtx} (hQ : Q.Fine) {m β k : Q.par.ι → ℕ} {ε τ Rsq : Q.par.ι → ℚ} (hm : PolyU Q.par m)
  (hβ : PolyU Q.par β) (hk : PolyU Q.par k) (hε : Poly Q.par ε) (hτ : Poly Q.par τ) (hR : Poly Q.par Rsq)
  {G W : ∀ j, Matrix (Fin (m (Q.π j))) (Fin (m (Q.π j))) ℤ} {t : ∀ j, Fin (m (Q.π j)) → ℚ} (hG : Poly Q.all G)
  (hW : Poly Q.all W) (ht : Poly Q.all t) (h : ∀ j, Input (β (Q.π j)) (k (Q.π j)) (Rsq (Q.π j)) (G j) (W j) (t j))
  (eps : ∀ i, 0 < ε i)
include hQ hm hβ hk hε hR hG hW ht h eps

variable [Extra] [Four.Sixteenth] [Four.Sixteenth.Ok]

include hτ in
/-- Proposition 38.1 (a): a uniform circuit with parameters `m`, `k`, `β`, `ε`, `τ`, `R₁²`, of size at most
`q 𝖲_k'(m + 1, R) poly(β)` and space at most `q poly(β)`; every output is a sorted subset of `ℰ_τ(t)` in `q poly(β)`
places, a set of at most `(m + 1) q` elements, and with probability at least `1 - ε` it is this set. -/
theorem prop_listDecoder [Extra.Had] (slack : ∀ i, Slack (β i) (τ i)) :
    let C j := listDecoder (β (Q.π j)) (k (Q.π j)) (ε (Q.π j)) (τ (Q.π j)) (Rsq (Q.π j)) (G j) (W j) (t j)
    let n i := listDen (m i) (τ i) (Rsq i) * listWidth (m i) (ε i) (τ i) (Rsq i)
    RTrial Q (fun i => listDen (m i) (τ i) (Rsq i) * szNext (k i) (m i) (radius (τ i) (Rsq i)))
      (fun i => listDen (m i) (τ i) (Rsq i)) n C (fun j => inRow (n (Q.π j))) ∧
    ∀ j, Listing (C j) (errors (G j) (1 - τ (Q.π j)) (t j)) (ε (Q.π j)) ∧
      (errors (G j) (1 - τ (Q.π j)) (t j)).encard ≤
        ((m (Q.π j) + 1) * listDen (m (Q.π j)) (τ (Q.π j)) (Rsq (Q.π j)) : ℕ) := by
  have hk' : PolyU Q.par fun i => kNext (k i) (m i) := hk.toPoly.nat_succ.un_min_right hm.un_succ
  have hρ : Poly Q.par fun i => radius (τ i) (Rsq i) :=
    ((Brief.of_poly hR).max (Brief.one.div (.of_poly hτ))).resize (by poly)
  have next i : 1 ≤ kNext (k i) (m i) ∧ kNext (k i) (m i) ≤ m i + 1 :=
    ⟨le_min (Nat.succ_pos _) (Nat.succ_pos _), min_le_right ..⟩
  refine ⟨((RTrial.listTrial hQ hm hβ hε hτ hR hG hW ht (h · |>.toData) (fun _ => slack _)
    (N := fun i => szNext (k i) (m i) (radius (τ i) (Rsq i))) (W := fun _ => 0) (.const 0)
    fun hK fine => ?_).absorb
      (.const 2) fun i => ?_).mono (fun _ => le_rfl) (hm.toPoly.listDen hτ hR) fun _ => (Nat.zero_add _).le,
    fun j => ⟨(h j).listing (slack _) (eps _), encard_errors_le (h j).form (h j).short (slack _).pos (slack _).le _⟩⟩
  · exact ctrial_unitsRuns fine (r := fun p => m p.1 + 1)
      (β := fun p => unitsBits (m p.1 + 1) (instBits (m p.1) (β p.1)))
      (k := fun p => kNext (k p.1) (m p.1)) (R := fun p => radius (τ p.1) (Rsq p.1)) hm.un_succ.weaken
      (unitsBits.polyU hm.un_succ (hm.un_instBits hβ)).weaken hk'.weaken hK.weaken hρ.weaken
      (fun p => ⟨(next _).1, (next _).2, one_le_radius (slack p.1)⟩) Poly.var.fst Poly.var.snd
      (fun p => p.2.2 ▸ (h p.1.1).unitsData (slack _)) (fun p => p.2.2 ▸ (h p.1.1).rankTwo_gram_le)
      fun p => p.2.2 ▸ (h p.1.1).bits_query (slack _) p.1.2.2
  · have one : 1 ≤ szNext (k i) (m i) (radius (τ i) (Rsq i)) :=
      Nat.le_floor (Nat.cast_one.trans_le (Four.one_le_szK (next i).1 (m i).succ_pos))
    nlinarith

/-- Proposition 38.1 (b): size at most `(2 m + 1) q 𝖲_k'(m + 1, R) poly(β)` and space at most `q poly(β)`, for
`τ = 1/(10 m)`. -/
theorem prop_oneDecoder [Extra.Had] (pos : ∀ i, 1 ≤ m i ∧ m i ≤ β i) :
    let C j := oneDecoder (β (Q.π j)) (k (Q.π j)) (ε (Q.π j)) (Rsq (Q.π j)) (G j) (W j) (t j)
    let n i := (2 * m i + 1) * oneWidth (m i) (ε i) (Rsq i)
    RTrial Q (fun i => (2 * m i + 1) *
        (listDen (m i) (1 / (10 * m i)) (Rsq i) * szNext (k i) (m i) (radius (1 / (10 * m i)) (Rsq i))))
      (fun i => listDen (m i) (1 / (10 * m i)) (Rsq i)) n C (fun j => inRow (n (Q.π j))) ∧
    ∀ j, Listing (C j) (errors (G j) 1 (t j)) (ε (Q.π j)) := by
  have hε' := Poly.div_shifts hm hε
  have hτ := Poly.tenth hm
  obtain ⟨circuit, lists⟩ := prop_listDecoder (fine_targets hQ hm hβ (h · |>.toData)) (m := fun p => m p.1)
    (β := fun p => oneBits (m p.1) (β p.1)) (k := fun p => k p.1) (ε := fun p => ε p.1 / (2 * m p.1 + 1))
    (τ := fun p => 1 / (10 * m p.1)) (Rsq := fun p => Rsq p.1) hm.weaken (hm.un_oneBits hβ).weaken hk.weaken hε'.weaken
    hτ.weaken hR.weaken hG.weaken⁺ hW.weaken⁺ poly_targets
    (fun p => (h p.1.1).shifts _) (fun p => div_pos (eps _) (by positivity))
    fun p => slack_oneBits (pos p.1).1 (pos p.1).2
  exact ⟨.oneTrial hQ hm hβ hG ht (h · |>.toData) (hm.toPoly.listDen hτ hR) (poly_oneWidth hm hε hR) circuit,
    fun j => listing_oneTrial (h j).form (h j).one_le (fun i => (lists ⟨⟨j, i, i.2⟩, _, rfl⟩).1)
      fun _ _ => length_of_listTrial⟩

end QL.Sharp
