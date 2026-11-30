/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Sieve.Group.Generators
public import QL.P01.Sieve.Group.Read
public import QL.Data.Matrix.Low
import QL.Data.ZModule.Hermite
import QL.Data.ZModule.Coord
import QL.Data.Arith.Digits
import QL.LinAlg.Form.Rational
import QL.Data.Height.Integer
import QL.P01.Pair.Signs
import QL.P01.Sieve.Group.Params
public import QLStatement.P01.Text.One.Sieve
public import QL.LinAlg.Canonical.Relations

/-! # The classical computations of Algorithm 4.10 and Theorem 5.2 take polynomial time -/

public section

/-! ## The elements of `Γ` and the contents of the registers of Section 4 are determined by their codes -/

namespace QL.Sieve

open F2 Matrix

variable {r k : ℕ} {G : Matrix (Fin r) (Fin r) ℤ}

instance : Enc.Injective (Gamma G k) := ⟨fun _ _ h => Gamma.ext (Enc.Injective.inj h)⟩

instance Tree.encInj {Λ : Type} [Enc Λ] [Enc.Injective Λ] : ∀ n, Enc.Injective (Tree r Λ n)
  | 0 => ‹_›
  | n + 1 => have : Enc.Injective (Tree r Λ n) := Tree.encInj n; inferInstanceAs (Enc.Injective (Node r (Tree r Λ n)))

end QL.Sieve

/-! ## The group `Γ`, the lists of Algorithm 4.10, Steps 1 and 2 of Theorem 5.2, the parameters of Table 5.1 -/

namespace QL

open Matrix Sieve F2 Gamma

private theorem abs_le_of_mem_BB {r : ℕ} {G p : Matrix (Fin r) (Fin r) ℤ} (hG : Matrix.PosDef G) (hp : p ∈ BB G)
    (a b : Fin r) : |p a b| ≤ 2 ^ (leafCount G + leafCount G) := by
  have square := Pair.entry_sq_le_of_mem_BB hG.map_intCast (ratM_mem_BB.2 hp) a b
  have diag : |ratM G b b| ≤ 2 ^ leafCount G := (Ht.intCast (R := ℚ) (abs_entry_le_leafCount G)).abs_le b b
  grw [le_abs_self (_ * _), abs_mul, IntMatrix.abs_inv_le, diag, ← pow_add] at square
  exact (Int.le_self_sq _).trans ((sq_abs _).trans_le (Int.cast_le (R := ℚ).1 (by simpa using square)))

/-- The matrix `G` modulo `2^k`, which is all that products in `Γ` depend on. -/
abbrev Sieve.formMod {r : ℕ} (G : Matrix (Fin r) (Fin r) ℤ) (k : ℕ) : Matrix (Fin r) (Fin r) (ZMod (2 ^ k)) :=
  G.map Int.cast

variable {Γ : Ctx} {r k : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ} {x y : ∀ i, Gamma (G i) (k i)}
  {n : Γ.ι → ℕ}

theorem Small.gamma (hr : PBd Γ r) (hk : PBd Γ k) : Small Γ (fun i => Gamma (G i) (k i)) fun _ _ => True :=
  (Small.finPi hr (.finPi hr (.residue hk))).of_leafCount_le fun _ x _ => ⟨x.mat, fun _ _ => trivial, le_rfl⟩

namespace Poly

/-! ### Products and inverses in `Γ` (after Lemma 2.5) -/

private theorem mat (hx : Poly Γ x) : Poly Γ fun i => (x i).mat := hx.of_enc fun _ => rfl

private theorem modulus (hk : PolyU Γ k) : Poly Γ fun i => 2 ^ k i := (const 2).nat_pow hk

/-- An element of `Γ`, from its matrix. -/
private theorem of_mat (hx : Poly Γ fun i => (x i).mat) : Poly Γ x := hx.of_enc fun _ => rfl

/-- A matrix of residues is no longer than its shape, which `B` shows, and the modulus allow. -/
private theorem residues {α : Γ.ι → Type} [∀ i, Enc (α i)] {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (α i)}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (ZMod (2 ^ k i))} (hk : PolyU Γ k) (hB : Poly Γ B) (hA : Poly Γ A) :
    Poly Γ A := hA.resize_shape hB (.residue hk.bd) fun _ _ _ => trivial

@[poly] theorem gamma_one (hr : PolyU Γ r) (hk : PolyU Γ k) : Poly Γ fun i => (1 : Gamma (G i) (k i)) :=
  (of_mat (matrix_zero (.fin hr) (.fin hr) (modulus hk).zmod_zero)).resize_small (.gamma hr.bd hk.bd) fun _ => trivial

theorem formMod (hk : PolyU Γ k) (hG : Poly Γ G) : Poly Γ fun i => formMod (G i) (k i) :=
  residues hk hG (hG.matrix_map ((modulus hk).weaken.zmod_intCast var))

private theorem mat_mul_form (hk : PolyU Γ k) (hG : Poly Γ fun i => Sieve.formMod (G i) (k i)) (hx : Poly Γ x) :
    Poly Γ fun i => (x i).mat * (G i).map Int.cast :=
  residues hk hG ((modulus hk).zmod_one.matrix_mul hG.enum_of_matrix hx.mat hG)

@[poly] theorem gamma_mul (hk : PolyU Γ k) (hG : Poly Γ fun i => Sieve.formMod (G i) (k i)) (hx : Poly Γ x)
    (hy : Poly Γ y) : Poly Γ fun i => x i * y i := by
  have product := residues hk hG ((modulus hk).zmod_one.matrix_mul hG.enum_of_matrix (mat_mul_form hk hG hx) hy.mat)
  refine of_mat (residues hk hG ?_)
  simp only [mul_mat, two_smul]
  exact (hx.mat.matrix_add hy.mat).matrix_add (product.matrix_add product)

private theorem iterate_geom {S : Type} [Ring S] (a x : S) (n : ℕ) :
    (fun t => x + a * t)^[n] 0 = (∑ j ∈ Finset.range n, a ^ j) * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Finset.sum_range_succ', add_mul, add_comm, ← mul_assoc, Finset.mul_sum]
    simp [pow_succ']

/-- The geometric series is summed by Horner's rule. -/
@[poly] theorem gamma_inv (hk : PolyU Γ k) (hG : Poly Γ fun i => Sieve.formMod (G i) (k i)) (hx : Poly Γ x) :
    Poly Γ fun i => (x i)⁻¹ := by
  have hr := hG.enum_of_matrix
  have hq := modulus hk
  have ratio : Poly Γ fun i => -(2 • ((x i).mat * (G i).map Int.cast) : Matrix _ _ _) := by
    simp only [two_smul]
    exact ((mat_mul_form hk hG hx).matrix_add (mat_mul_form hk hG hx)).matrix_neg
  refine of_mat (residues hk hG (matrix_neg (congr ?_ fun _ => iterate_geom ..)))
  exact iterate hk (matrix_zero hr hr hq.zmod_zero)
    (hx.mat.weaken.matrix_add (hq.zmod_one.weaken.matrix_mul hr.weaken ratio.weaken var))
    ((Small.like hG (.residue hk.bd)).mono fun _ _ _ _ _ => trivial)

@[poly] theorem gamma_lift (hx : Poly Γ x) : Poly Γ fun i => (x i).lift := hx.mat.matrix_map var.zmod_val.int_natCast

@[poly] theorem digit (hr : PolyU Γ r) (hk : PolyU Γ k) (hn : PolyU Γ n) {z : ∀ i, V (r i * r i)} (hz : Poly Γ z) :
    Poly Γ fun i => digit (G i) (k i) (n i) (z i) := by
  have hq := modulus hk
  have entries : Poly Γ fun i => of fun a b =>
      ((2 ^ n i * (z i (finProdFinEquiv (a, b))).val : ℕ) : ZMod (2 ^ k i)) := by poly
  exact (of_mat (entries.congr fun i => by ext; simp [Gamma.digit])).resize_small (.gamma hr.bd hk.bd) fun _ => trivial

/-! ### Algorithm 4.10 -/

@[poly] theorem liftMap (hr : PolyU Γ r) (hk : PolyU Γ k) (hG : Poly Γ fun i => Sieve.formMod (G i) (k i))
    (hx : Poly Γ x) (hn : PolyU Γ n) {v : ∀ i, V (r i * r i + 1)} (hv : Poly Γ v) :
    Poly Γ fun i => liftMap (x i) (n i) (v i) :=
  have power : Poly Γ fun i => if v i 0 = 1 then x i else 1 :=
    (ite' (hv.app fin_zero).zmod_val.nat_eq_zero (gamma_one hr hk) hx).congr fun i => by
      have h (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
      obtain e | e := h (v i 0) <;> simp [e, ZMod.val_one]
  gamma_mul hk hG power (digit hr hk hn hv.fin_tail)

@[poly] theorem firstList (hr : PolyU Γ r) (hk : PolyU Γ k) {b : ∀ i, List (V (r i * r i))} (hb : Poly Γ b) :
    Poly Γ fun i => firstList (G i) (k i) (b i) := by
  have h0 := pi_zero (.fin (hr.un_mul hr)) (const (0 : ZMod 2))
  poly [Sieve.firstList]

theorem solutions (hr : PolyU Γ r) {μ : Γ.ι → ℕ} {o : ∀ i, Fin (r i) → Fin (μ i) → V (r i * r i + 1)} (ho : Poly Γ o) :
    Poly Γ fun i l => solution (o i l) := by
  have hD := (hr.un_mul hr).un_succ
  have h0 := pi_zero (.fin hD) (const (0 : ZMod 2))
  refine lam (.fin hr) ?_
  simp only [solution_eq_ite]
  refine (orthList hD.weaken (ho.weaken.app var).ofFn_fun (Γ := Γ.all fun i => Fin (r i))).share fun basis => ?_
  clear ho
  poly

theorem nextEntries (hr : PolyU Γ r) (hk : PolyU Γ k) (hG : Poly Γ fun i => Sieve.formMod (G i) (k i))
    {L : ∀ i, Fin (r i) → Gamma (G i) (k i)} (hL : Poly Γ L) (hn : PolyU Γ n)
    {z : ∀ i, Fin (r i) → Option (V (r i * r i))} (hz : Poly Γ z) :
    Poly Γ fun i l => nextEntry (L i l) (n i) (z i l) := by
  refine lam (.fin hr) ?_
  poly [Sieve.nextEntry]

/-! ### Theorem 5.2, Steps 1 and 2 -/

section
variable {W p : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ} (hG : Poly Γ G) (form : ∀ i, Matrix.PosDef (G i))
include hG form

theorem small_BB (hr : PolyU Γ r) :
    Small Γ (fun i => Matrix (Fin (r i)) (Fin (r i)) ℤ) fun i p => p ∈ BB (G i) :=
  (Small.finPi hr.bd (.finPi hr.bd (.int_abs_le_two_pow (hG.leafCount.add hG.leafCount)))).mono fun i _ =>
    abs_le_of_mem_BB (form i)

/-- The lattice `p J^♯`, in Hermite normal form. -/
private theorem image (hr : PolyU Γ r) {p : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ} (hp : Poly Γ p)
    (mem : ∀ i, p i ∈ BB (G i)) : Poly Γ fun i => Sieve.image (p i) := by
  have columns := (hp.resize_small (small_BB hG form hr) mem).transpose_sq.rows.ofFn_fun
  exact (intSpan_bits (.fin hr) hr.bd columns (hr.bd.of_le fun _ => List.length_ofFn.le)
    (hG.leafCount.add hG.leafCount) fun i => List.forall_mem_ofFn_iff.2 fun j c =>
      abs_le_of_mem_BB (form i) (mem i) c j).congr fun i =>
    (congrArg _ (List.setOfPred_mem_ofFn _)).trans (Matrix.range_mulVecLin _).symm

/-- A list of orthogonal unimodular summands has few bits. -/
theorem _root_.QL.Small.unitsOk (hr : PolyU Γ r) :
    Small Γ (fun i => List (Submodule ℤ (Fin (r i) → ℤ))) fun i l => UnitsOk (G i) l := by
  have one := (small_BB hG form hr).image (f := fun _ p => Sieve.image p)
    (image hG.weaken (fun _ => form _) hr.weaken var fun p => p.2.2)
  refine (one.list hr.bd).mono fun i l h => ⟨(h.length_le_card (form i)).trans_eq (Fintype.card_fin _), ?_⟩
  obtain ⟨ps, mem, -, rfl⟩ := h.exists_list (form i)
  exact List.forall_mem_map.2 fun p hp => ⟨p, (mem p hp).1, rfl⟩

omit hG form in
@[poly] theorem _root_.QL.Low.pairings (hk : PBd Γ k) : Low Γ fun i => Sieve.pairings (W i) (x i) :=
  .of_int hk fun i a b => by
    grw [Sieve.pairings, of_apply, Int.abs_eq_natAbs, ZMod.natAbs_valMinAbs_le, Nat.div_le_self, Nat.cast_pow,
      Nat.cast_ofNat]

omit form in
theorem pairings (hk : PolyU Γ k) (hW : Poly Γ W) (hx : Poly Γ x) : Poly Γ fun i => pairings (W i) (x i) := by
  have hr := hG.enum_of_matrix
  have products := (const 1).matrix_mul hr hW ((const 1).matrix_mul hr hx.gamma_lift hW.transpose_sq)
  let N i := (W i * ((x i).lift * (W i)ᵀ)).map fun z => (-(z : ZMod (2 ^ k i))).valMinAbs
  have hN : Poly Γ N := products.matrix_map ((modulus hk).weaken.zmod_intCast var).zmod_neg.zmod_valMinAbs
  exact (Low.pairings hk.bd).resize (const 1) hr hr hN.transpose_sq (.cells hG)

omit form in
theorem mapWith (hk : PBd Γ k) (hI : Poly Γ fun i => (ratM (W i))⁻¹)
    (hn : Poly Γ fun i => Sieve.pairings (W i) (x i)) :
    Poly Γ fun i => mapWith (G i) (ratM (W i))⁻¹ (Sieve.pairings (W i) (x i)) := by
  have hr := hG.enum_of_matrix
  poly [Sieve.mapWith]

omit form in
theorem sieve_retain {I p : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ} (hI : Poly Γ I) (hp : Poly Γ p) :
    Poly Γ fun i => retain (G i) (I i) (p i) := by
  have hr := hG.enum_of_matrix
  have dual : Poly Γ fun i => p i * I i := (const 1).matrix_mul hr hp hI
  have test : Poly Γ fun i => p i * p i = p i ∧ (p i)ᵀ * ratM (G i) = ratM (G i) * p i ∧
      ∀ a b, ((p i * I i) a b).den = 1 :=
    (((const 1).matrix_mul hr hp hp).eq hp).and' ((((const 1).matrix_mul hr hp.transpose_sq hG.matrix_intCast).eq
      ((const 1).matrix_mul hr hG.matrix_intCast hp)).and' (by poly))
  exact ite' test (hp.matrix_map (φ := fun _ => Rat.num) var.rat_num).some none

/-- The sublattices for the final list of Step 2. -/
theorem images (hr : PolyU Γ r) {q : ∀ i, List (Matrix (Fin (r i)) (Fin (r i)) ℤ)} (mem : ∀ i, ∀ p ∈ q i, p ∈ BB (G i))
    (hl : Poly Γ fun i => (q i).foldl Pair.splitBy []) :
    Poly Γ fun i => ((q i).foldl Pair.splitBy []).map Sieve.image :=
  have boolean i := signs_boolean (form i)
  have split i := (boolean i).toIdems.foldl_splitBy (mem i)
  have few i := ((boolean i).toIdems.length_le_ncard_atoms (split i).1 (split i).2).1.trans (boolean i).ncard_atoms_le
  hl.list_map_small (hr.bd.of_le fun i => (few i).trans_eq (Fintype.card_fin _))
    ((small_BB hG form hr).mono fun i p hp => ((split i).1 p hp).1)
    (image hG.weaken (fun _ => form _) hr.weaken var fun p => ((split _).1 _ p.2.2).1)

end

/-! ### Table 5.1 -/

variable {R : Γ.ι → ℚ}

theorem un_parD (hr : PolyU Γ r) (hR : Poly Γ R) : PolyU Γ fun i => parD (r i) (R i) := by
  poly [parD, parLam]

theorem un_parKappa (hr : PolyU Γ r) (hR : Poly Γ R) : PolyU Γ fun i => parKappa (r i) (R i) := by
  have hd := un_parD hr hR
  poly [parKappa]

theorem un_outcomes (hr : PolyU Γ r) (hn : PolyU Γ n) : PolyU Γ fun i => outcomes (r i) (n i) := by
  poly [outcomes]

theorem copies_of (hr : PolyU Γ r) (hn : PolyU Γ n) : Poly Γ fun i => copies (r i) (n i) := by
  have hμ := un_outcomes hr hn
  have digits : PBd Γ fun i => 1 + (outcomes (r i) (n i)).size + (r i * r i + 1).size * n i :=
    ((PBd.const 1).add hμ.bd.lg).add (((hr.bd.mul hr.bd).add (.const 1)).lg.mul hn.bd)
  refine resize_small (by poly [copies]) (.nat_le_two_pow digits) fun i => ?_
  rw [copies, pow_add, pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.lt_size_self _).le)
    ((Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le ..)).trans (Nat.pow_le_pow_left (Nat.lt_size_self _).le _))

theorem parN (hr : PolyU Γ r) (hR : Poly Γ R) : Poly Γ fun i => parN (r i) (R i) := copies_of hr (un_parKappa hr hR)

end Poly

end QL
