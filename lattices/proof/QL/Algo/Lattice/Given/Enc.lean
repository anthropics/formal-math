/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Lattice.Given.Filtration
import QL.Algo.Lattice.Given.Sizes
public import QL.Data.ZModule.Subgroup
public import QL.Run.Short.Basic
import QL.Poly.Tactic.Enc.Derive

/-! # Encodings of module lattices and of queries; sizes of sublattices

Paper 1, Lemma C.1 (c), and Lemma 11.6 in polynomial time. -/

public section

namespace QL

open Matrix Module Euclid

attribute [fields] instEncGiven

/-! ## How queries are written -/

section
open QL.BinaryTree

instance {r : ℕ} : Dec (Given r) := ⟨fun v => ⟨dec v.hd, dec v.tl⟩, fun q => by
  simp [show enc q = enc (q.G, q.Z) from rfl]⟩

namespace FiltQuery

/-- The tree tells a number beside the two matrices. -/
def Tells (v : BinaryTree) : Prop := v.hd = nil ∧ ¬v.tl = nil

@[no_expose] instance : DecidablePred Tells := fun _ => instDecidableAnd

/-- The part that holds the two matrices. -/
def matrices (v : BinaryTree) : BinaryTree := if Tells v then v.tl.tl else v

private theorem not_tells {r : ℕ} (q : Given r) : ¬Tells (enc q) := fun ⟨empty, rest⟩ => by
  obtain rfl : r = 0 := (Common.length_items_enc q.G).symm.trans (congrArg (·.items.length) empty)
  exact rest rfl

theorem enc_eq {x : FiltQuery} (h : x.n = x.q.ringDegree) : enc x = enc x.q := ite_eq_left h

/-- A nonzero module lattice is written as its two matrices. -/
theorem Valid.enc_eq {x : FiltQuery} (h : x.Valid) (hk : 1 ≤ x.k) : enc x = enc x.q :=
  FiltQuery.enc_eq (Given.Valid.ringDegree_eq h hk).symm

private theorem enc_ne {x : FiltQuery} (h : x.n ≠ x.q.ringDegree) : enc x = nil ⫶ enc x.n ⫶ enc x.q := ite_eq_right h

theorem leafCount_matrices_le (x : FiltQuery) : leafCount x.q.G + leafCount x.q.Z ≤ leafCount x := by
  by_cases h : x.n = x.q.ringDegree
  exacts [(congrArg size (enc_eq h)).ge, (le_add_left le_add_self).trans (congrArg size (enc_ne h)).ge]

private theorem tells_iff (x : FiltQuery) : Tells (enc x) ↔ x.n ≠ x.q.ringDegree :=
  ⟨fun tells h => not_tells x.q (enc_eq h ▸ tells), fun h => enc_ne h ▸ ⟨rfl, nofun⟩⟩

private theorem matrices_enc (x : FiltQuery) : matrices (enc x) = enc x.q := by
  by_cases h : x.n = x.q.ringDegree
  · rw [matrices, ite_eq_right (mt (tells_iff x).1 (not_not.2 h)), enc_eq h]
  · rw [matrices, ite_eq_left ((tells_iff x).2 h), enc_ne h]
    rfl

private theorem degree_enc (x : FiltQuery) :
    (if Tells (enc x) then (enc x).tl.hd else enc x.q.ringDegree) = enc x.n := by
  by_cases h : x.n = x.q.ringDegree
  · rw [ite_eq_right (mt (tells_iff x).1 (not_not.2 h)), h]
  · rw [ite_eq_left ((tells_iff x).2 h), enc_ne h]
    rfl

/-- The query of rank `r` that is read off a tree. -/
def ofTree (r : ℕ) (v : BinaryTree) : FiltQuery :=
  ⟨dec (if Tells v then v.tl.hd else enc (dec (matrices v) : Given r).ringDegree), r, dec (matrices v)⟩

theorem ofTree_enc (x : FiltQuery) : ofTree (matrices (enc x)).hd.items.length (enc x) = x := by
  rw [show (matrices (enc x)).hd.items.length = x.r from matrices_enc x ▸ Common.length_items_enc x.q.G, ofTree,
    matrices_enc, Dec.dec_enc, degree_enc, Dec.dec_enc]

/-- The rank is the number of rows of the Gram matrix. -/
instance : Dec FiltQuery := ⟨fun v => ofTree (matrices v).hd.items.length v, ofTree_enc⟩

variable {Γ : Ctx} {r n : Γ.ι → ℕ} {q : ∀ i, Given (r i)} {x : Γ.ι → FiltQuery} {v : Γ.ι → BinaryTree}

@[poly] theorem _root_.QL.Poly.given_ringDegree (h : Poly Γ q) : Poly Γ fun i => (q i).ringDegree :=
  have hr := (Given.poly_G h).enum_of_matrix
  .option_getD (.list_find? (.list_range hr.un.un_succ)
    (.decide (((Poly.const 1).matrix_pow (Given.poly_Z h).weaken (by poly)).eq
      ((Poly.const (1 : ℚ)).matrix_one hr).matrix_neg.weaken))) (.const 0)

private theorem poly_tells (h : Poly Γ v) : Poly Γ fun i => Tells (v i) :=
  h.val_hd.val_eq_nil.and' h.val_tl.val_eq_nil.not

private theorem poly_matrices (h : Poly Γ v) : Poly Γ fun i => matrices (v i) := (poly_tells h).ite' h.val_tl.val_tl h

@[poly] theorem poly_q (h : Poly Γ x) : Poly Γ fun i => (x i).q :=
  (poly_matrices (v := fun i => enc (x i)) h).of_enc fun i => matrices_enc (x i)

@[poly] theorem poly_n (h : Poly Γ x) : Poly Γ fun i => (x i).n :=
  have tree : Poly Γ fun i => (enc (x i) : BinaryTree) := h
  have degree : Poly Γ fun i => (enc (x i).q.ringDegree : BinaryTree) := (poly_q h).given_ringDegree
  ((poly_tells tree).ite' tree.val_tl.val_hd degree).of_enc fun i => degree_enc (x i)

@[poly] theorem _root_.QL.Poly.filtQuery_mk (hn : Poly Γ n) (hq : Poly Γ q) :
    Poly Γ fun i => FiltQuery.mk (n i) (r i) (q i) :=
  have tree : Poly Γ fun i => (enc (q i) : BinaryTree) := hq
  have told : Poly Γ fun i => (enc (n i, q i) : BinaryTree) := hn.mk hq
  (hn.eq hq.given_ringDegree).ite' tree ((Poly.const nil).val_cons told)

theorem _root_.QL.PolyDec.filtQuery : PolyDec Γ fun _ => FiltQuery :=
  let Δ := Γ.all fun _ => BinaryTree
  have tree : Poly Δ fun p => p.2.1 := .var
  have body := poly_matrices tree
  have rows := PolyEnum.fin body.val_hd.val_items.un_length
  have lattice : Poly Δ fun p => (dec (matrices p.2.1) : Given (matrices p.2.1).hd.items.length) :=
    ((PolyDec.matrix rows rows .rat).app body.val_hd).mk ((PolyDec.matrix rows rows .rat).app body.val_tl)
  have degree : Poly Δ fun p => (enc (dec (matrices p.2.1) : Given (matrices p.2.1).hd.items.length).ringDegree :
      BinaryTree) := lattice.given_ringDegree
  (PolyDec.nat.app ((poly_tells tree).ite' tree.val_tl.val_hd degree)).filtQuery_mk lattice

end FiltQuery

end

noncomputable instance instSigEncFiltSig : InterfaceCode filtSig := ⟨enc, fun _ => inferInstance⟩

/-- The bits of the entries of the HNF basis of a sublattice with `covol² ≤ 2^g`, for a Gram matrix of height `m`. -/
@[expose] def hnfBits (r m g : ℕ) : ℕ := r + ((r * (m + r) + r * (m + r)) * r + g)

@[poly] theorem PBd.hnfBits {Γ : Ctx} {r m g : Γ.ι → ℕ} (hr : PBd Γ r) (hm : PBd Γ m) (hg : PBd Γ g) :
    PBd Γ fun i => hnfBits (r i) (m i) (g i) := by poly [QL.hnfBits]

/-- The entries of the HNF basis, by Lemma C.1 (a), (b). -/
theorem abs_hnfOf_le {r m g : ℕ} {G : Matrix (Fin r) (Fin r) ℚ} (hG : G.PosDef) (ht : Ht m G)
    {W : Submodule ℤ (Fin r → ℤ)} (h : (gramOf G W).det ≤ 2 ^ g) (j k) : |hnfOf W j k| ≤ 2 ^ hnfBits r m g := by
  have hb := isGram_vecsOf hG
  have eigen := ht.eigen_ge hG
  rw [Fintype.card_fin, two_mul] at eigen
  exact abs_hnfOf_le_of_covol hb W eigen ((hb.covol_sq W).trans_le (mod_cast h)) j k

variable {Γ : Ctx} {r g n m a : Γ.ι → ℕ} {q : ∀ i, Given (r i)} {G Z : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ}
  {W W' : ∀ i, Submodule ℤ (Fin (r i) → ℤ)} {L : Γ.ι → ℚ}

theorem abs_hnfOf_le_leafCount {r : ℕ} (W : Submodule ℤ (Fin r → ℤ)) (j k) : |hnfOf W j k| ≤ 2 ^ leafCount W :=
  abs_le_of_leafCount ((leafCount_apply_le (hnfOf W j) k).trans ((leafCount_le_of_mem (l := List.ofFn (hnfOf W))
    (List.mem_ofFn.2 ⟨j, rfl⟩)).trans (Nat.le_add_left _ (leafCount (0 : Fin r → ℤ)))))

/-- Lemma C.1 (c), first assertion, for a Gram matrix of height `m`. -/
theorem Small.sublattice_ht (hr : PBd Γ r) (hm : PBd Γ m) (ht : ∀ i, Ht (m i) (G i)) (hp : ∀ i, (G i).PosDef)
    (hg : PBd Γ g) : Small Γ (fun i => Submodule ℤ (Fin (r i) → ℤ)) fun i W => (gramOf (G i) W).det ≤ 2 ^ g i :=
  (intSub hr (hr.hnfBits hm hg)).mono fun i _ => abs_hnfOf_le (hp i) (ht i)

theorem det_term_le {r : ℕ} {G : Matrix (Fin r) (Fin r) ℚ} (hG : G.PosDef) {X} {hX : IsDiscreteLattice X} {Y W}
    (hY : List.map (latOf (vecsOf G)) Y = terms hX) (hW : W ∈ Y) : ((gramOf G W).det : ℝ) ≤ max 1 (covolume X ^ 2) := by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hW
  rw [← (isGram_vecsOf hG).covol_sq, (latOf_term hY hj).2]
  refine (pow_le_pow_left₀ (hX.mono ((degree _).term j).2.le).covol_pos.le (covol_term_le _ j) 2).trans ?_
  rcases max_choice 1 (covolume X) with e | e <;> simp [e]

/-- The terms of the canonical filtration of a sublattice `X` with `(covol X)² ≤ 2^g`. -/
private theorem Small.terms (hr : PBd Γ r) (low : Low Γ G) (hp : ∀ i, (G i).PosDef) (hg : PBd Γ g)
    {X : ∀ i, Submodule ℤ (EuclideanSpace ℝ (Fin (r i)))} {hX : ∀ i, IsDiscreteLattice (X i)}
    (rk_le : ∀ i, latticeRank (X i) ≤ r i) (covol_le : ∀ i, covolume (X i) ^ 2 ≤ 2 ^ g i) :
    Small Γ (fun i => List (Submodule ℤ (Fin (r i) → ℤ))) fun i Y => Y.map (latOf (vecsOf (G i))) = terms (hX i) := by
  obtain ⟨_, hm, ht⟩ := low
  refine ((sublattice_ht hr hm ht hp hg).list (hr.add (.const 1))).mono fun i Y e => ⟨?_, fun W hW => ?_⟩
  · simpa [← List.length_map (latOf (vecsOf (G i))), e, Euclid.terms] using! (degree (hX i)).len_le_rk.trans (rk_le i)
  · exact mod_cast (det_term_le (hp i) e hW).trans (max_le (one_le_pow₀ one_le_two) (covol_le i))

namespace Small

variable (hG : Poly Γ G) (hp : ∀ i, (G i).PosDef)
include hG hp

/-- P01 Lemma C.1 (c), first assertion: a sublattice `W` with `(covol W)² ≤ 2^g` has few bits. That `W` is saturated is
not needed. -/
theorem sublattice (hg : PBd Γ g) (hr : Known hG.enum_of_matrix.un.bd := by poly)
    (low : Known (Low.of_poly hG) := by poly) :
    Small Γ (fun i => Submodule ℤ (Fin (r i) → ℤ)) fun i W => (gramOf (G i) W).det ≤ 2 ^ g i :=
  have ⟨_, hm, ht⟩ := low
  .sublattice_ht hr hm ht hp hg

/-- The same for a bound that is computed. -/
theorem det_le (hL : Poly Γ L) (hr : Known hG.enum_of_matrix.un.bd := by poly)
    (low : Known (Low.of_poly hG) := by poly) :
    Small Γ (fun i => Submodule ℤ (Fin (r i) → ℤ)) fun i W => (gramOf (G i) W).det ≤ L i :=
  (sublattice hG hp hL.leafCount hr low).mono fun _ _ h => h.trans (le_two_pow_leafCount _)

/-- The canonical filtration has few bits (the paragraph on representations after P01 Lemma 11.5). -/
theorem filtrationOf : Small Γ (fun i => List (Submodule ℤ (Fin (r i) → ℤ))) fun i Y => Y = filtrationOf (G i) := by
  have terms := det_le hG hp ((Poly.const 1).rat_max (.det (.const 1) hG))
  refine (terms.list (hG.enum_of_matrix.un.bd.add (.const 1))).mono ?_
  rintro i _ rfl
  have h := isGram_vecsOf (hp i)
  refine ⟨?_, fun W hW => ?_⟩
  · simpa [← List.length_map (latOf (vecsOf (G i))), h.map_filtrationOf, Euclid.terms] using!
      (degree _).len_le_rk.trans ((h.rk_latOf ⊤).trans_le (finrank_le_dim _))
  · have := det_term_le (hp i) h.map_filtrationOf hW
    rw [h.covol_top_sq] at this
    exact mod_cast this

end Small

theorem Ht.det_le {r m : ℕ} {G : Matrix (Fin r) (Fin r) ℚ} (h : Ht m G) : G.det ≤ 2 ^ (r * (m + r)) :=
  (le_abs_self _).trans (by simpa using h.det.abs_le () ())

namespace Poly

theorem given_rank (hq : Poly Γ q) : PolyU Γ r := by poly

@[poly] theorem given_mk (hG : Poly Γ G) (hZ : Poly Γ Z) : Poly Γ fun i => Given.mk (G i) (Z i) := hG.mk hZ

@[poly] theorem given_pow (hq : Poly Γ q) (hm : PolyU Γ m) (hr : Known hq.given_rank := by poly)
    (action : Known (Low.of_poly (Given.poly_Z hq)) := by poly) : Poly Γ fun i => (q i).pow (m i) :=
  (Given.poly_G hq).mk (.matrix_pow (.const 1) (Given.poly_Z hq) hm (PolyEnum.fin hr) action)

@[poly] theorem hnfOf (hW : Poly Γ W) : Poly Γ fun i => hnfOf (W i) := hnfBasis_finrank hW

/-- The size of a rational matrix is also bounded through its format and its height. -/
theorem resize_low {c : Γ.ι → ℕ} {A : ∀ i, Matrix (Fin (r i)) (Fin (c i)) ℚ} (hA : Poly Γ A) (hr : PolyU Γ r)
    (hc : PolyU Γ c) (h : Low Γ A) : Poly Γ A :=
  have ⟨_, hm, ht⟩ := h
  resize_min (.ratHt hr.bd hc.bd hm) ht hA

/-- The size of `W` bounds the entries of its basis. -/
theorem low_hnfOf (hW : Poly Γ W) : Low Γ fun i => QL.hnfOf (W i) :=
  .of_int hW.leafCount fun _ => abs_hnfOf_le_leafCount _

section
variable (hr : PolyU Γ r) (hW : Poly Γ W) (basis : Low Γ fun i => QL.hnfOf (W i))
include hr hW

theorem un_subRank : PolyU Γ fun i => finrank ℤ (W i) := .of_le (by poly) hr fun _ => finrank_le_dim _

include basis

/-- The matrix `L M Bᵀ` for the basis `B` of `W`; heights bound the sizes. -/
private theorem mul_basis {L : ∀ i, Matrix (Fin (finrank ℤ (W i))) (Fin (r i)) ℚ} (hL : Poly Γ L) (hG : Poly Γ G)
    (left : Low Γ L) (low : Low Γ G) :
    (Poly Γ fun i => L i * G i * ((QL.hnfOf (W i)).map (↑))ᵀ) ∧
      Low Γ fun i => L i * G i * ((QL.hnfOf (W i)).map (↑))ᵀ :=
  have rank := un_subRank hr hW
  have card : PBd Γ fun i => Fintype.card (Fin (r i)) := hr.bd.of_le fun _ => (Fintype.card_fin _).le
  have height := (left.mul low card).mul basis.intCast.transpose card
  ⟨(mul_transpose₂ (const 1) ((matrix_mul (const 1) (.fin hr) hL hG (.fin rank)).resize_low rank hr (left.mul low card))
    (hW.hnfOf.matrix_intCast.resize_low rank hr basis.intCast) (.fin rank) (.fin rank)).resize_low rank rank height,
    height⟩

private theorem gramOf_low (hG : Poly Γ G) (low : Low Γ G) :
    (Poly Γ fun i => QL.gramOf (G i) (W i)) ∧ Low Γ fun i => QL.gramOf (G i) (W i) := by
  simp only [QL.gramOf, rowsGram_eq]
  exact mul_basis hr hW basis (hW.hnfOf.matrix_intCast.resize_low (un_subRank hr hW) hr basis.intCast) hG basis.intCast
    low

/-- P01 Lemma C.1 (c) for `W`, with heights; `Poly.given_sub` is the printed form. -/
theorem given_sub_low (hq : Poly Γ q) (form : Low Γ fun i => (q i).G) (action : Low Γ fun i => (q i).Z) :
    (Poly Γ fun i => (q i).sub (W i)) ∧ (Low Γ fun i => ((q i).sub (W i)).G) ∧ Low Γ fun i => ((q i).sub (W i)).Z :=
  have rank := un_subRank hr hW
  have card : PBd Γ fun i => Fintype.card (Fin (finrank ℤ (W i))) := rank.bd.of_le fun _ => (Fintype.card_fin _).le
  have ⟨unit, height⟩ := gramOf_low hr hW basis (.matrix_one (const 1) (.fin hr)) .one
  have inverse := height.inv card
  have left := inverse.mul basis.intCast card
  have ⟨gram, gramLow⟩ := gramOf_low hr hW basis (Given.poly_G hq) form
  have ⟨restricted, restrictedLow⟩ := mul_basis hr hW basis ((matrix_mul (const 1) (.fin hr)
    ((unit.matrix_inv (const 1) (.fin rank)).resize_low rank rank inverse)
    (hW.hnfOf.matrix_intCast.resize_low rank hr basis.intCast) (.fin rank)).resize_low rank hr left)
    (Given.poly_Z hq) left action
  ⟨gram.mk restricted, gramLow, restrictedLow⟩

end

@[poly] theorem gramOf (hG : Poly Γ G) (hW : Poly Γ W) (hr : Known hG.enum_of_matrix := by poly)
    (low : Known (Low.of_poly hG) := by poly) : Poly Γ fun i => gramOf (G i) (W i) :=
  (gramOf_low (PolyEnum.un hr) hW hW.low_hnfOf hG low).1

/-- P01 Lemma C.1 (c): the Gram matrix of `W` and the matrix of `ζ` on `W` are computed in polynomial time. -/
@[poly] theorem given_sub (hq : Poly Γ q) (hW : Poly Γ W) : Poly Γ fun i => (q i).sub (W i) :=
  (given_sub_low hq.given_rank hW hW.low_hnfOf hq (.of_poly (Given.poly_G hq)) (.of_poly (Given.poly_Z hq))).1

@[poly] theorem termPairs {Y : ∀ i, List (Submodule ℤ (Fin (r i) → ℤ))} (hY : Poly Γ Y) :
    Poly Γ fun i => termPairs (Y i) := hY.list_zip hY.list_tail

derive_poly unary TermPair.rank

/-- The rank of a pair is at most the dimension. -/
theorem pair_rank {p : ∀ i, TermPair (r i)} (hp : Poly Γ p) (hr : PolyU Γ r) : PolyU Γ fun i => (p i).rank :=
  .of_le (by poly) hr fun _ => (Nat.sub_le ..).trans (finrank_le_dim _)

derive_poly TermPair.det

/-- P01 Lemma 11.6 (a), the time. -/
@[poly] theorem stepLe (hG : Poly Γ G) (ha : PolyU Γ a) (hL : Poly Γ L) (hW : Poly Γ W) (hW' : Poly Γ W') :
    Poly Γ fun i => StepLe (G i) (a i) (L i) (W i) (W' i) := by poly [StepLe]

/-- P01 Lemma 11.6 (a), the time, for the quotients of a chain. -/
@[poly] theorem compared {Y : ∀ i, List (Submodule ℤ (Fin (r i) → ℤ))} (hG : Poly Γ G) (ha : PolyU Γ a) (hL : Poly Γ L)
    (hY : Poly Γ Y) : Poly Γ fun i => compared (G i) (a i) (L i) (Y i) := by
  poly [QL.compared]

@[poly] theorem belowOf {Y : ∀ i, List (Submodule ℤ (Fin (r i) → ℤ))} {c : Γ.ι → List (ℚ × ℚ)} (hr : PolyU Γ r)
    (hY : Poly Γ Y) (hc : Poly Γ c) : Poly Γ fun i => belowOf (Y i) (c i) := by poly [QL.belowOf]

end Poly

theorem Feas.askGiven (hn : Poly Γ n) (hq : Poly Γ q) (hp : ∀ i, (q i).G.PosDef) :
    Feas Γ (fun _ => filtAns) fun i => Alg.ask (S := filtSig) ⟨n i, r i, q i⟩ :=
  .ask (S := fun _ => filtSig) (hn.filtQuery_mk hq) (.filtrationOf (Given.poly_G hq) hp)

/-- The query for a sublattice `W`. -/
theorem Feas.askFiltration (hn : Poly Γ n) (hq : Poly Γ q) (hW : Poly Γ W) (hp : ∀ i, (q i).G.PosDef)
    (columns : Known hq.given_rank := by poly) (form : Known (Low.of_poly (Given.poly_G hq)) := by poly)
    (action : Known (Low.of_poly (Given.poly_Z hq)) := by poly) :
    Feas Γ (fun _ => filtAns) fun i => askFiltration (n i) (q i) (W i) := by
  replace columns : PolyU Γ r := columns
  replace form : Low Γ fun i => (q i).G := form
  have h i := isGram_vecsOf (hp i)
  have h' i := isGram_vecsOf ((h i).basisOf (W i)).posDef
  have basis := hW.hnfOf
  have rank := Poly.un_subRank columns hW
  obtain ⟨sub, ⟨m, hm, ht⟩, -⟩ := Poly.given_sub_low columns hW hW.low_hnfOf hq form action
  have bits := rank.bd.mul (hm.add rank.bd)
  have answers := (Small.terms rank.bd ⟨m, hm, ht⟩ (fun i => (h' i).posDef) bits
    (fun i => ((h' i).rk_latOf ⊤).trans_le (finrank_le_dim _))
    fun i => (h' i).covol_top_sq.trans_le (mod_cast (ht i).det_le)).mono fun i Y (e : Y = filtrationOf _) =>
      e ▸ (h' i).map_filtrationOf
  have outputs := Small.terms columns.bd form hp bits (fun i => ((h i).rk_latOf (W i)).trans_le (finrank_le_dim _))
    (fun i => ((h i).covol_sq _).trans_le (mod_cast (ht i).det_le)) (hX := fun i => (h i).isLat _)
  have rows : PolyEnum Γ fun i => Fin (finrank ℤ (W i)) := .fin rank
  refine resize_sure ((ask (S := fun _ => filtSig) (hn.filtQuery_mk sub) answers).bind
    (pure (.list_map .var (.int_map ?_ .var ?_)))) outputs fun i => askFiltration_sure (h i) _ _ <;> poly

end QL
