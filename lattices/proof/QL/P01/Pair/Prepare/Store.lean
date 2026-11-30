/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Pair.Prepare.Scheme
public import QL.P01.Pair.PolyReduced
import QL.P01.Pair.Poly

/-! # The circuit that prepares a class state, and the action on its register -/

public section

namespace QL.Pair

open Crypto Crypto.Quantum Matrix QL.Ket
open Sieve (permRep)

/-! ## The map `F` in coordinates -/

namespace Scheme.Ok

variable {ι V : Type} [AddCommGroup V] {r ν : ℕ} {P : Scheme ι V r ν} (h : P.Ok)

/-- The basis in which the entries of `F` are computed, as a tuple of members of `L`. -/
private abbrev basisTuple (k : Fin r) : P.L := ⟨P.base k, h.mem_base k⟩

/-- The tuple whose members have the coordinates `z j`. -/
noncomputable abbrev tuple (z : Fin ν → Fin r → ℤ) : Fin ν → P.L := fun j => h.lift (z j)

private theorem tuple_eq_comb (z : Fin ν → Fin r → ℤ) : h.tuple z = comb h.basisTuple (of z)ᵀ :=
  funext fun j => Subtype.ext (by simp [lift, comb, latticePoint_apply])

variable [Fintype ι]

include h in
private theorem card_eq [Enumeration ι] (he : IsBasis P.e P.L ℚ) : Enumeration.card ι = r := by
  have := h.lat
  have dimension := Module.finrank_eq_card_basis (.mk he.indep he.span_eq_top.ge)
  simpa [Enumeration.card_eq] using dimension

/-- The test for `Y ∈ 𝒴`, if `s_* = √q`. -/
theorem tuple_mem_iff (he : IsBasis P.base P.L ℚ) {q : ℚ} (star : P.sStar = √q) {z : Fin ν → Fin r → ℤ} :
    h.tuple z ∈ P.tuples ↔ LinearIndependent ℤ (of z)ᵀ.row ∧ ∀ j, quad P.S (latticePoint P.base (z j)) ≤ max q 0 := by
  have := h.lat
  have short (x : ℚ) : √x ≤ √q ↔ x ≤ max q 0 := by
    rw [Real.sqrt_le_iff, and_iff_right (Real.sqrt_nonneg _), Real.sq_sqrt']
    norm_cast
  refine and_congr ?_ (forall_congr' fun j => ?_)
  · rw [tuple_eq_comb, spans_comb_iff he, Sieve.spans_iff]
  · rw [star]
    exact short _

/-- `F` on `𝒴`, as a string. -/
private noncomputable def value (z : Fin ν → Fin r → ℤ) := P.string (P.labelOf (h.tuple z))

open Classical in
private theorem enc_toStore (z : Fin ν → Fin r → ℤ) :
    enc (h.toStore (h.tuple z)) = enc (if h.tuple z ∈ P.tuples then some (h.value z) else none) := by
  by_cases mem : h.tuple z ∈ P.tuples
  · rw [h.toStore_of_mem mem, ite_eq_left mem]
    rfl
  · rw [h.toStore_of_notMem mem, ite_eq_right mem]
    rfl

open Classical in
/-- `T_Y` and `B_Y` for `Y ∈ 𝒴`. -/
@[expose] noncomputable def parts (z : Fin ν → Fin r → ℤ) : Option (Matrix (Fin r) (Fin ν) ℤ × (Fin r → ι → ℚ)) :=
  if h.tuple z ∈ P.tuples then some ((split r (h.tuple z)).2, vecs (split r (h.tuple z)).1) else none

theorem parts_eq_some {z : Fin ν → Fin r → ℤ} {x} (e : h.parts z = some x) :
    h.tuple z ∈ P.tuples ∧ x = ((split r (h.tuple z)).2, vecs (split r (h.tuple z)).1) := by
  simpa [parts, eq_comm] using e

/-- The entries `𝗀` and `T` of a basis state that occurs are those of a value of `F`. -/
private theorem exists_value (he : IsBasis P.base P.L ℚ) (l : P.Occ) :
    ∃ z, h.tuple z ∈ P.tuples ∧ (P.string l.1).2 = (h.value z).2 := by
  obtain ⟨l, Y, hY, gram, grams, hnf⟩ := l
  obtain ⟨z, rfl⟩ : ∃ z, Y = h.tuple z :=
    ⟨fun j => intSolve P.base (Y j), funext fun j => Subtype.ext (he.latticePoint_intSolve (Y j).2).symm⟩
  exact ⟨z, hY, Prod.ext gram (Prod.ext grams hnf)⟩

end Scheme.Ok

/-! ## The maps `F` and `F'` and the action on the register in polynomial time -/

/-- The radius `s_*` of Proposition 3.8 and Theorem 34.3 is the root of a rational number. -/
theorem poly_radius {Γ : Ctx} {r d : Γ.ι → ℕ} {sSq : Γ.ι → ℚ} (hr : Poly Γ r) (hd : Poly Γ d) (hs : Poly Γ sSq) :
    ∃ q : Γ.ι → ℚ, Poly Γ q ∧ ∀ i, radius (r i) (d i) (sSq i) = √(q i) :=
  have rank := Brief.of_poly hr.rat_natCast
  have level := Brief.of_poly hd.rat_natCast
  ⟨fun i => sSq i * (r i + 2 * d i) / 3, Brief.resize (by poly) (by poly), fun i => by push_cast; rfl⟩

section
variable {Γ : Ctx} {ι V : Γ.ι → Type} [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] {r ν w : Γ.ι → ℕ}

section
variable {L : ∀ i, Submodule ℤ (ι i → ℚ)} (lat : ∀ i, (L i).IsLattice ℚ) {e : ∀ i, Fin (r i) → L i}
  {T : ∀ i, Matrix (Fin (r i)) (Fin (ν i)) ℤ} (basis : ∀ i, IsBasis (vecs (e i)) (L i) ℚ)
  (spans : ∀ i, Sieve.Spans (T i))
include lat basis spans

omit [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] in
/-- The heights of `B_Y` and `T_Y`. -/
private theorem low_split (lowT : Low Γ T) (hr : PBd Γ r) (hν : PBd Γ ν) (lowE : Low Γ fun i => of (vecs (e i))) :
    (Low Γ fun i => of (vecs (split (r i) (comb (e i) (T i))).1)) ∧
      Low Γ fun i => (split (r i) (comb (e i) (T i))).2 := by
  simp only [split_comb (basis _) (spans _), vecs_comb]
  exact ⟨(lowT.hnfTransform hr fun i => Sieve.spans_iff.1 (spans i)).intCast.transpose.mul lowE (by simpa using hr),
    lowT.hnf hr hν⟩

variable [∀ i, Enc.Injective (ι i)] (hι : PolyEnum Γ ι) (hν : PolyU Γ ν) (he : Poly Γ fun i => vecs (e i))
  (hT : Poly Γ T)
include hι hν he hT

/-- Section 33, before Definition 33.5: the second sentence of Lemma 3.3 holds for every lattice. The pair `(B_Y, T_Y)`
is computed from the coordinates of `Y` in a basis. -/
theorem poly_split (hr : Known hT.enum_of_matrix := by poly) :
    (Poly Γ fun i => vecs (split (r i) (comb (e i) (T i))).1) ∧ Poly Γ fun i => (split (r i) (comb (e i) (T i))).2 := by
  have transform := Poly.hnfTransform (.fin hν) hT (fun i => Sieve.spans_iff.1 (spans i)) hr
  simp only [split_comb (basis _) (spans _), vecs_comb]
  exact ⟨(Poly.const 1).matrix_mul hι transform.matrix_intCast.transpose_sq he.matrix_of hr, .hnf (.fin hν) hT hr⟩

end

variable [∀ i, Fintype (ι i)] [∀ i, AddCommGroup (V i)]

namespace Scheme

variable (Γ) in
/-- The data of the scheme and the codes of the classes of `r` vectors are computed in polynomial time. -/
structure Fast (P : ∀ i, Scheme (ι i) (V i) (r i) (ν i)) : Prop where
  S : Poly Γ fun i => (P i).S
  Ω : Poly Γ fun i => (P i).Ω
  star : ∃ q : Γ.ι → ℚ, Poly Γ q ∧ ∀ i, (P i).sStar = √(q i)
  rank : PolyU Γ r
  ν : PolyU Γ ν
  e : Poly Γ fun i => (P i).e
  base : Poly Γ fun i => (P i).base
  baseForm : Poly Γ fun i => gramOn (P i).S.bilin (P i).base
  lowBase : Low Γ fun i => of (P i).base
  lowInv : Low Γ fun i => (gramOn (P i).S.bilin (P i).base)⁻¹
  codes : Poly (Γ.ext (fun i => Fin (r i) → ι i → ℚ) fun i y => ∀ k, y k ∈ (P i).L) fun p k =>
    (P p.1).code ((P p.1).ψ ⟨p.2.1 k, p.2.2 k⟩)
  small : Small Γ (fun _ => ℤ) fun i c => ∃ a k, c = (P i).code a k
  mem : ∀ i l j, (P i).recover l j ∈ (P i).L
  basis : ∀ i, IsBasis (P i).e (P i).L ℚ
  basis' : ∀ i, IsBasis (P i).base (P i).L ℚ

namespace Fast

variable {P : ∀ i, Scheme (ι i) (V i) (r i) (ν i)} (F : Fast Γ P) {h : ∀ i, (P i).Ok}
include F

local_rules [le, weaken] Fast

/-! ### The maps -/

private theorem codes_of {y : ∀ i, Fin (r i) → (P i).L} (hy : Poly Γ fun i => vecs (y i)) :
    Poly Γ fun i k => (P i).code ((P i).ψ (y i k)) :=
  (F.codes.le (Ctx.Le.refl.cut hy fun i k => (y i k).2)).resize_small
    (.finPi F.rank.bd (.finPi F.rank.bd F.small)) fun _ _ _ => ⟨_, _, rfl⟩

private theorem ofStore_mem {i} (l : (h i).Store) (j) : Ok.ofStore l j ∈ (P i).L := by
  cases l
  exacts [zero_mem _, F.mem ..]

/-- The members of `𝒴` have small coordinates. -/
private theorem exists_short (h : ∀ i, (P i).Ok) {q : Γ.ι → ℚ} (hq : Poly Γ q) :
    Γ.Bdd fun i a => ∀ z, quad (P i).S (latticePoint (P i).base z) ≤ max (q i) 0 → ∀ k, |z k| ≤ 2 ^ a :=
  exists_coord_le F.lowInv (by poly) (fun i => (h i).posDef) fun i => (F.basis' i).indep

omit F in
/-- Integer coordinates as contents of the registers. -/
private theorem reduce (hw : PolyU Γ w) {z : ∀ i, Fin (ν i) → Fin (r i) → ℤ} (hz : Poly Γ z) :
    Poly Γ fun i j c => (z i j c : ZMod (2 ^ w i)) :=
  have modulus := (Poly.const 2).nat_pow hw
  hz.fun_map (φ := fun i (z : Fin (r i) → ℤ) c => (z c : ZMod (2 ^ w i)))
    (Poly.var.fun_map (modulus.weaken.weaken.zmod_intCast .var))

variable [∀ i, Enc.Injective (ι i)]

omit [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] F in
/-- The operator `U_γ` on the register, if `move` finds `γ a` from the encoding of `a`; `red` tests that the first entry
encodes classes. -/
theorem store_move {γ : ∀ i, V i ≃ₗ[ℤ] V i} {move : ∀ i, (Fin (r i) → ℤ) → V i}
    {red : ∀ i, (Fin (r i) → ℤ) → Fin (r i) → ℤ}
    (poly_red : Poly (Γ.all fun i => Fin (r i) → Fin (r i) → ℤ) fun p k => red p.1 (p.2.1 k))
    (fix : ∀ i a, red i ((P i).code a) = (P i).code a)
    (poly_move : Poly (Γ.all fun i => Fin (r i) → Fin (r i) → ℤ) fun p k => (P p.1).code (move p.1 (p.2.1 k)))
    (move_code : ∀ i a, move i ((P i).code a) = γ i a) {l : ∀ i, (h i).Store} (hl : Poly Γ l) :
    Poly Γ fun i => γ i • l i := by
  let next i (c : Fin (r i) → ℤ) := (P i).code (move i c)
  have strings : Poly Γ fun i => Option.map (fun a => (P i).string a.1) (l i) :=
    hl.of_enc fun i => by cases l i <;> rfl
  let moveAll i (s : Str (r i) (ν i)) : Str (r i) (ν i) :=
    if (fun k => red i (s.1 k)) = s.1 then (fun k => next i (s.1 k), s.2) else s
  let Δ := Γ.ext (fun i => Str (r i) (ν i)) fun i s => (l i).map (fun a => (P i).string a.1) = some s
  have codes : Poly Δ fun p => p.2.1.1 := Poly.var.fst
  have images : Poly Δ fun p k => next p.1 (p.2.1.1 k) :=
    poly_move.le (Ctx.Le.refl.ext.cut codes fun _ => trivial)
  have test := (poly_red.le (Ctx.Le.refl.ext.cut codes fun _ => trivial)).eq codes
  have moved := strings.option_map (f := moveAll) (test.ite' (images.mk Poly.var.snd) .var)
  refine moved.of_enc fun i => ?_
  rcases l i with _ | a
  · rfl
  · exact congrArg (fun s => enc (some s)) ((ite_eq_left (funext fun _ => fix i _)).trans
      (Prod.ext (funext fun k => congrArg _ (move_code i _)) rfl))

private theorem gramOp {ω : ∀ i, Matrix (ι i) (ι i) ℚ} {B : ∀ i, Fin (r i) → ι i → ℚ} (hω : Poly Γ ω)
    (hB : Poly Γ B) (low : Low Γ fun i => of (B i)) : Poly Γ fun i => gramOp (P i).S (ω i) (B i) :=
  have hι := F.S.enum_of_matrix
  (Low.resize (low_gram hι.card_bd ((Low.of_poly F.S).mul (.of_poly hω) hι.card_bd) low) (.const 1) (.fin F.rank)
    (.fin F.rank) (gram.poly ((Poly.const 1).matrix_mul hι F.S hω) hB (.fin F.rank))).congr fun _ =>
      Matrix.ext fun _ _ => congrArg (_ ⬝ᵥ ·) (mulVec_mulVec ..).symm

/-- The Gram data of a family. -/
theorem entries {B : ∀ i, Fin (r i) → ι i → ℚ} (hB : Poly Γ B) (low : Low Γ fun i => of (B i)) :
    Poly Γ fun i => (gramOn (P i).S.bilin (B i), gramSets (P i).S (P i).Ω (B i)) :=
  (Low.resize (low_gram F.S.enum_of_matrix.card_bd (.of_poly F.S) low) (.const 1) (.fin F.rank) (.fin F.rank)
    (gram.poly F.S hB (.fin F.rank))).mk (F.Ω.list_map (.finset_image .var
      (F.weaken.weaken.gramOp .var hB.weaken⁺ (low.le Ctx.Le.refl.ext.ext))))

section
variable {z : ∀ i, Fin (ν i) → Fin (r i) → ℤ} (mem : ∀ i, (h i).tuple (z i) ∈ (P i).tuples)
include mem

omit [∀ i, Enc.Injective (ι i)] in
/-- The coordinates of a tuple in `𝒴` are short and have full rank. -/
private theorem of_mem : (Low Γ fun i => of (z i)) ∧ ∀ i, Sieve.Spans (of (z i))ᵀ := by
  obtain ⟨q, hq, star⟩ := F.star
  obtain ⟨a, ha, short⟩ := F.exists_short h hq
  have test i := ((h i).tuple_mem_iff (F.basis' i) (star i)).1 (mem i)
  exact ⟨.of_int ha fun i j => short i _ ((test i).2 j), fun i => Sieve.spans_iff.2 (test i).1⟩

omit [∀ i, Enc.Injective (ι i)] in
/-- The heights of `B_Y` and `T_Y` on `𝒴`. -/
theorem low_parts : (Low Γ fun i => of (vecs (split (r i) ((h i).tuple (z i))).1)) ∧
    Low Γ fun i => (split (r i) ((h i).tuple (z i))).2 := by
  simpa only [← Ok.tuple_eq_comb] using low_split (fun i => (h i).lat) (e := fun i => (h i).basisTuple) F.basis'
    (F.of_mem mem).2 (F.of_mem mem).1.transpose F.rank.bd F.ν.bd F.lowBase

/-- `T_Y` and `B_Y` on `𝒴`. -/
private theorem split (hz : Poly Γ z) :
    Poly Γ fun i => ((split (r i) ((h i).tuple (z i))).2, vecs (split (r i) ((h i).tuple (z i))).1) := by
  have hr := PolyEnum.fin F.rank
  have hν := PolyEnum.fin F.ν
  obtain ⟨low, spans⟩ := F.of_mem mem
  obtain ⟨basis, form⟩ := poly_split (fun i => (h i).lat) (e := fun i => (h i).basisTuple) F.basis' spans
    F.S.enum_of_matrix F.ν F.base (low.transpose.resize (.const 1) hr hν (.transpose hr hz.matrix_of hν)) hr
  simp only [← Ok.tuple_eq_comb] at basis form
  exact ((F.low_parts mem).2.resize (.const 1) hr hν form).mk
    ((F.low_parts mem).1.resize (.const 1) hr F.S.enum_of_matrix basis)

/-- `F` on `𝒴`, from `T_Y` and `B_Y`. -/
private theorem value
    (parts : Poly Γ fun i =>
      ((Pair.split (r i) ((h i).tuple (z i))).2, vecs (Pair.split (r i) ((h i).tuple (z i))).1)) :
    Poly Γ fun i => (h i).value (z i) :=
  have entries := F.entries parts.snd (F.low_parts mem).1
  (F.codes_of parts.snd).mk (entries.fst.mk (entries.snd.mk parts.fst))

end

/-- Polynomially many bits hold the three entries. -/
private theorem small_store : Small Γ (fun i => (h i).Store) fun _ _ => True := by
  obtain ⟨q, hq, star⟩ := F.star
  obtain ⟨a, ha, short⟩ := F.exists_short h hq
  have test i {z} := (h i).tuple_mem_iff (F.basis' i) (star i) (z := z)
  have entries i z (hz : (h i).tuple z ∈ (P i).tuples) j := short i _ (((test i).1 hz).2 j)
  have coords : Small Γ (fun i => Fin (ν i) → Fin (r i) → ℤ) fun i z => (h i).tuple z ∈ (P i).tuples :=
    (Small.finPi F.ν.bd (.finPi F.rank.bd (.int_abs_le_two_pow ha))).mono entries
  have values := coords.image (f := fun i z => ((h i).value z).2)
    (F.weaken.value (h := fun p => h p.1) (·.2.2) (F.weaken.split (h := fun p => h p.1) (·.2.2) .var)).snd
  obtain ⟨m, hm, le⟩ := (Small.finPi F.rank.bd (.finPi F.rank.bd F.small)).prod values
  refine .of_le (hm.add (.const 2)) ?_
  rintro i (_ | l) -
  · exact Nat.le_add_left ..
  · have string_le : leafCount ((P i).string l.1) ≤ m i :=
      le i _ ⟨fun _ _ => ⟨_, _, rfl⟩, (h i).exists_value (F.basis' i) l⟩
    exact (Nat.add_comm 2 _).trans_le (Nat.add_le_add_right string_le 2)

/-- The same for the strings that occur. -/
theorem small_strings : Small Γ (fun i => Option (Str (r i) (ν i))) fun i s => s ∈ Set.range (Ok.toStr (h := h i)) := by
  obtain ⟨m, hm, le⟩ := F.small_store (h := h)
  refine .of_le hm ?_
  rintro i _ ⟨l, rfl⟩
  exact (congrArg BinaryTree.size ((h i).enc_toStr l)).trans_le (le i l trivial)

omit [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] F in
/-- The string that the register holds. -/
theorem string : Poly (Γ.all fun i => (h i).Store) fun p => Ok.toStr p.2.1 :=
  Poly.var.of_enc fun p => ((h p.1).enc_toStr _).symm

/-- The coordinates of the members of `F'(l)`. -/
private theorem backward {l : ∀ i, (h i).Store} (tuple : Poly Γ fun i => Ok.ofStore (l i)) :
    Poly Γ fun i => (h i).backward (l i) :=
  .lam (.fin F.ν) (poly_intSolve (poly_forms F.S F.e (.fin F.rank)).snd.weaken (tuple.weaken.app .var)
    (fun _ => (h _).posDef) (fun _ => F.basis _) fun _ => F.ofStore_mem ..)

/-- `T_Y` and `B_Y`, from the coordinates of the tuple: the norms are tested first, so that the rest works on small
numbers. -/
theorem parts (form : Poly Γ fun i => gramOn (P i).S.bilin (P i).base) {z : ∀ i, Fin (ν i) → Fin (r i) → ℤ}
    (hz : Poly Γ z) : Poly Γ fun i => (h i).parts (z i) := by
  classical
  obtain ⟨q, hq, star⟩ := F.star
  obtain ⟨a, ha, short⟩ := F.exists_short h hq
  have test_iff i := (h i).tuple_mem_iff (F.basis' i) (star i) (z := z i)
  let Short i := ∀ j, quad (P i).S (latticePoint (P i).base (z i j)) ≤ max (q i) 0
  have norms : Poly Γ Short := by
    simp only [Short, ← quad_gram]
    exact .forall_enum hz.enum_of_fun ((form.weaken.quad (hz.weaken.app .var).ratV).rat_le (by poly))
  have low : Low (Γ.sub Short) fun p => (of (z p.1))ᵀ := .of_int ha.weakenSub fun p k j => short _ _ (p.2 j) k
  have rank : Poly (Γ.sub Short) fun p => LinearIndependent ℤ (of (z p.1))ᵀ.row :=
    .linearIndependent_int (low.resize (.const 1) (.fin F.rank.weakenSub) (.fin F.ν.weakenSub)
      (Poly.transpose (.fin F.rank) hz.matrix_of (.fin F.ν)).weakenSub).rows
  have test : Poly Γ fun i => (h i).tuple (z i) ∈ (P i).tuples :=
    (norms.and rank).congr_iff fun i => and_comm.trans (test_iff i).symm
  exact test.ite ((F.le Ctx.Le.refl.sub).split (·.2) hz.weakenSub).some .none

/-- `F`, from `T_Y` and `B_Y`. -/
theorem toStore_of_parts {z : ∀ i, Fin (ν i) → Fin (r i) → ℤ} (parts : Poly Γ fun i => (h i).parts (z i)) :
    Poly Γ fun i => (h i).toStore ((h i).tuple (z i)) := by
  let Δ := Γ.ext _ fun i x => (h i).parts (z i) = some x
  have held (p : Δ.ι) := (h p.1).parts_eq_some p.2.2
  have string := parts.option_map (f := fun i _ => (h i).value (z i))
    (F.weaken.value (h := fun p => h p.1) (fun p => (held p).1) (Poly.var.congr fun p => (held p).2))
  refine (string.of_enc fun i => ?_).resize_small F.small_store fun _ => trivial
  rw [(h i).enc_toStore, Ok.parts]
  split <;> rfl

variable {A : Γ.ι → Type} [∀ i, Enc (A i)] (hw : PolyU Γ w)
include hw

omit [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Fintype (ι i)] [∀ i, Enc.Injective (ι i)] F

private theorem sub {s : ∀ i, Samples (ν i) (r i) (w i) (A i)} {z : ∀ i, Fin (ν i) → Fin (r i) → ℤ} (hs : Poly Γ s)
    (hz : Poly Γ z) : Poly Γ fun i j => ((s i j).1 - fun c => (z i j c : ZMod (2 ^ w i)), (s i j).2) :=
  hs.fun_map₂ (φ := fun _ x z => (x.1 - z, x.2)) (reduce hw hz) (by poly)

private theorem add {s : ∀ i, Samples (ν i) (r i) (w i) (A i)} {z : ∀ i, Fin (ν i) → Fin (r i) → ℤ} (hs : Poly Γ s)
    (hz : Poly Γ z) : Poly Γ fun i j => ((s i j).1 + fun c => (z i j c : ZMod (2 ^ w i)), (s i j).2) :=
  hs.fun_map₂ (φ := fun _ x z => (x.1 + z, x.2)) (reduce hw hz) (by poly)

end Fast

end Scheme

end

/-! ## The circuits -/

variable [Extra]

namespace Scheme.Fast

variable {Q : QCtx} {ι V : Q.all.ι → Type} [∀ j, Fintype (ι j)] [∀ j, Enumeration (ι j)]
  [∀ j, Enc (ι j)] [∀ j, Enc.Injective (ι j)] [∀ j, AddCommGroup (V j)] {r ν w : Q.par.ι → ℕ}
  {P : ∀ j, Scheme (ι j) (V j) (r (Q.π j)) (ν (Q.π j))} (F : Fast Q.all P) {h : ∀ j, (P j).Ok}
include F

section
variable (hν : PolyU Q.par ν) (hw : PolyU Q.par w)
  {A W : Q.all.ι → Type} [∀ j, Enc (A j)] [∀ j, Enc.Injective (A j)] [∀ j, Enc (W j)] [∀ j, Enc.Injective (W j)]
  {T : ∀ j, Staged Unit ((Fin (r (Q.π j)) → ZMod (2 ^ w (Q.π j))) × A j)}
  (hT : QStg Q False ⊤ ⊤ T)
include hν hT

omit F [∀ j, Enc.Injective (A j)] in
/-- The sampler on `ν` sets of fresh qubits, then the circuit `E`. -/
theorem _root_.QL.Pair.stg_samples {B : Q.all.ι → Type} [∀ j, Enc (B j)] {R : ∀ j, B j → Prop}
    {E : ∀ j, Staged (Samples (ν (Q.π j)) (r (Q.π j)) (w (Q.π j)) (A j)) (B j)}
    (hE : (Q.Reg fun j => Samples (ν (Q.π j)) (r (Q.π j)) (w (Q.π j)) (A j)) → QStg Q False ⊤ R E) :
    QStg Q False ⊤ R fun j => .seq (.map fun (_ : Unit) _ => ()) (.seq (.each _ fun _ => T j) (E j)) := by
  have hQ := hT.ok
  have copies := QStg.eachFin_all hQ hν hT.src hT.tgt (E := fun j _ => T j) hT.weakenPar
  have start := QStg.injection (Q := Q) (f := fun j (_ : Unit) (_ : Fin (ν (Q.π j))) => ()) fun _ _ => ()
  exact start.seq (copies.seq (hE copies.tgt.small))

include hw

omit hν hT in
private theorem stg_subtracting (hQ : Q.Ok)
    (samples : Q.Reg fun j => Samples (ν (Q.π j)) (r (Q.π j)) (w (Q.π j)) (A j)) {work : ∀ j, (h j).Store → W j}
    (value : Poly (Q.on fun j => (h j).Store) fun p => (work p.1 p.2.1, (h p.1).backward p.2.1)) :
    QStg Q False ⊤ ⊤ fun j => subtracting (w := w (Q.π j)) (A := A j) fun l => (work j l, (h j).backward l) := by
  have store : Q.Reg fun j => (h j).Store := F.small_store
  let held := (Q.reg fun j => (h j).Store).ext _ fun p y => y = (work p.1 p.2.1, (h p.1).backward p.2.1)
  have number : Poly held.all fun p => p.2.1.2 := Poly.var.snd
  have subtract := QStg.injection (Q := held)
    (A := fun p => Samples (ν (Q.π p.1.1)) (r (Q.π p.1.1)) (w (Q.π p.1.1)) (A p.1.1))
    (f := fun p s j => ((s j).1 - fun i => (p.2.1.2 j i : ZMod (2 ^ w (Q.π p.1.1))), (s j).2))
    (fun p s j => ((s j).1 + fun i => (p.2.1.2 j i : ZMod (2 ^ w (Q.π p.1.1))), (s j).2)) (fun _ _ => by simp)
    (Fast.sub (hQ.poly hw).weaken⁺ .var number.weaken)
    (Fast.add (hQ.poly hw).weaken⁺ .var number.weaken)
  have erase := subtract.writes (v := fun _ => id) [] fun _ _ _ => rfl
  unfold subtracting
  staged

/-- The circuit in stages. `F(Y)` is `out` of an intermediate result `v`, which is
held meanwhile; `F'` is computed together with its intermediate results. -/
theorem stg_classStagesVia {K : Q.all.ι → Type} [∀ j, Enc (K j)] [∀ j, Enc.Injective (K j)]
    {v : ∀ j, (Fin (ν (Q.π j)) → Fin (r (Q.π j)) → ℤ) → K j} {out : ∀ j, K j → (h j).Store}
    (hv : Poly (Q.on fun j => Samples (ν (Q.π j)) (r (Q.π j)) (w (Q.π j)) (A j)) fun p => v p.1 p.2.1.coords)
    (hout : Poly (Q.on K) fun p => out p.1 p.2.1) {work : ∀ j, (h j).Store → W j}
    (hwork : Poly (Q.on fun j => (h j).Store) fun p => (work p.1 p.2.1, Ok.ofStore p.2.1)) :
    QStg Q False ⊤ ⊤ fun j => classStagesBy (T j)
      (.computing (fun s => v j s.coords) (fun b => v j b.2.coords) fun x => .writes (fun s => (out j x, s)) (·.1))
      fun l => (work j l, (h j).backward l) := by
  have hQ := hT.ok
  refine stg_samples hν hT fun samples => .seq ?_ (F.stg_subtracting hw hQ samples
    (hwork.fst.mk (F.weaken.backward hwork.snd)))
  have register : Q.Reg fun j => (h j).Reg (w (Q.π j)) (A j) := (F.small_store.prod samples).mono fun _ _ _ => ⟨⟨⟩, ⟨⟩⟩
  have values := samples.image (f := fun j s => v j s.coords) hv
  refine .computing hQ (.of_small samples) (.of_small register) (.of_small values) hv
    (hv.le (Ctx.Le.refl.ext.cut Poly.var.snd fun _ => trivial)) (fun _ s _ => ⟨s, trivial, rfl⟩)
    (fun _ b _ => ⟨b.2, trivial, rfl⟩) (.writes (.map (hQ.ext values) ?_ ?_ (fun _ => Prod.snd) ?_ Poly.var.snd
      (fun _ _ _ => rfl) (fun _ _ => id) nofun) [false] fun _ _ _ => rfl)
  · exact (QCtx.Occ.of_small samples.weaken).mono fun _ _ _ => trivial
  · exact (QCtx.Occ.of_small register.weaken).mono fun _ _ _ => trivial
  · exact (hout.le (Ctx.Le.refl.ext.cut .var fun _ => trivial)).weaken.mk .var

/-- The circuit on strings, for a stage `C` that writes the string of a basis state that occurs. -/
theorem stg_classStagesBy {C : ∀ j, Staged (Samples (ν (Q.π j)) (r (Q.π j)) (w (Q.π j)) (A j)) _}
    {F' : ∀ j, Option (Str (r (Q.π j)) (ν (Q.π j))) → W j × _}
    (compute : (Q.Reg fun j => Samples (ν (Q.π j)) (r (Q.π j)) (w (Q.π j)) (A j)) →
      QStg Q False ⊤ (fun j x => x.1 ∈ Set.range (Ok.toStr (h := h j))) C)
    (back : ∀ j (l : (h j).Store), (F' j (Ok.toStr l)).2 = (h j).backward l)
    (value : Poly (Q.on fun j => (h j).Store) fun p => F' p.1 (Ok.toStr p.2.1)) :
    QStg Q False ⊤ (fun j x => x.1 ∈ Set.range (Ok.toStr (h := h j))) fun j => classStagesBy (T j) (C j) (F' j) := by
  refine stg_samples hν hT fun samples => (compute samples).seq ?_
  have same j (x : (h j).Reg (w (Q.π j)) (A j)) : enc (Prod.map Ok.toStr id x) = enc x :=
    congrArg (· ⫶ enc x.2) ((h j).enc_toStr x.1)
  exact ((F.stg_subtracting hw hT.ok samples (value.congr fun p => Prod.ext rfl (back ..))).along
    (fun j => (h j).along_subtracting (h j).toStr_injective (h j).enc_toStr (back j)) same same).iff (by simp) (by simp)

end

/-- `U_γ` on the register of the class state as a stage. -/
theorem stg_move (hQ : Q.Ok) {rev : Prop} {γ : ∀ j, V j ≃ₗ[ℤ] V j}
    (forward : Poly (Q.on fun j => (h j).Store) fun p => γ p.1 • p.2.1)
    (backward : Poly (Q.on fun j => (h j).Store) fun p => (γ p.1)⁻¹ • p.2.1) :
    QStg Q rev ⊤ ⊤ fun j => Staged.writes (fun l : (h j).Store => γ j • l) id :=
  .writes (.bijection (fun j l => (γ j)⁻¹ • l) (fun _ _ => inv_smul_smul ..) (fun _ _ => smul_inv_smul ..) forward
    backward hQ F.small_store F.small_store) [] fun _ _ _ => rfl

end Scheme.Fast

end QL.Pair
