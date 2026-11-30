/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Eight.Isometry.SharpTexts
public import QL.P01.Apply.Text
public import QL.P01.CodesText
import QL.Cited.HBD17.Groups
import QL.Algo.Lattice.Rat.Sizes
import QL.Lattice.Geometry.Codes
import QL.P01.Eight.Isometry.Blocks
import QL.LinAlg.Integer.Codes

/-! # The algorithms of Section 42 with the circuits of Part 5: steps and quantum space

The bounds are the printed ones without the factor `β^C`. -/

public section

namespace QL

open Matrix Alg Pair Codes
open scoped Pointwise

/-! ## The classical steps of the algorithms of Section 42 take polynomial time -/

section
variable {Γ : Ctx} {c : ℕ}

/-! ### Remark 42.2 -/

namespace Pair

namespace ResidueQuery

/-- `B Aᵀ (A Aᵀ)⁻¹` -/
private theorem poly_quotient {m n : Γ.ι → ℕ} {A B : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℚ}
    (hm : PolyEnum Γ fun i => Fin (m i)) (hn : PolyU Γ n) (square : Square Γ m) (hA : Poly Γ A) (hB : Poly Γ B)
    (lA : Low Γ A) (lB : Low Γ B) : Poly Γ fun i => B i * (A i)ᵀ * (A i * (A i)ᵀ)⁻¹ := by
  have gram := lA.mul lA.transpose (by poly)
  have mixed := lB.mul lA.transpose (by poly)
  have inverse := gram.inv hm.card_bd
  refine (mixed.mul inverse hm.card_bd).sized (.const 1) square (.matrix_mul (.const 1) hm ?_ ?_)
  · exact mixed.sized (.const 1) square (by poly)
  · exact inverse.sized (.const 1) square (gram.sized (.const 1) square (by poly)).matrix_inv

variable {q : Γ.ι → ResidueQuery} {V : ∀ i, Blocks ((q i).m + (q i).m)} (hq : Poly Γ q)
include hq

/-- A matrix with `2m` rows and columns has four times as many cells as `G₁`. -/
private theorem format {J : Γ.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] (hJ : PolyEnum Γ J)
    (card : ∀ i, Enumeration.card (J i) = (q i).m + (q i).m) : Format Γ J fun i => Fin ((q i).m + (q i).m) := by
  refine .of_cells hJ (.fin (by poly)) ((PBd.const 4).mul (poly_G₁ hq).leafCount) fun i => ?_
  grw [← card_mul_card_le (q i).G₁, card, Enumeration.card_fin, Enumeration.card_fin]
  exact le_of_eq (by ring)

private theorem format_sum : Format Γ (fun i => Fin (q i).m ⊕ Fin (q i).m) fun i => Fin ((q i).m + (q i).m) :=
  format hq (by poly) fun i => by simp [Enumeration.card_eq]

private theorem low_basis : Low Γ fun i => (q i).basis :=
  (Low.one.fromBlocks .zero (Low.of_poly (poly_R hq)).intCast (.smul (by poly) .one)).sub fun _ _ _ => ⟨_, _, rfl⟩

private theorem poly_basis : Poly Γ fun i => (q i).basis :=
  (low_basis hq).sized (.const 1) (format_sum hq) (by poly [basis])

private theorem poly_form : Poly Γ fun i => Residue.form (q i).G₁ (q i).G₂ (q i).c := by poly [Residue.form]

/-- The Gram matrix of `𝖬`. -/
private theorem poly_gram (basis : Poly Γ fun i => (q i).basis)
    (form : Poly Γ fun i => Residue.form (q i).G₁ (q i).G₂ (q i).c) : Poly Γ fun i => (q i).call.G :=
  have low : Low Γ fun i => Residue.form (q i).G₁ (q i).G₂ (q i).c := .smul (by poly)
    ((Low.of_poly (poly_G₁ hq)).intCast.fromBlocks .zero .zero (.smul (by poly) (Low.of_poly (poly_G₂ hq)).intCast))
  (((low_basis hq).transpose.mul low (by poly)).mul (low_basis hq) (by poly)).sized (.const 1)
    (format hq (by poly) fun _ => Enumeration.card_fin _) (by poly)

private theorem low_kept (hV : Poly Γ V) : Low Γ fun i => (q i).kept (q i).basis (q i).call.G (V i) :=
  ((low_basis hq).mul (Low.of_poly hV.fst).intCast (by poly)).or_zero fun i a j => by
    simp only [kept, of_apply]
    split
    exacts [.inl rfl, .inr rfl]

/-- The difference of the two forms on the columns of `B`. -/
private theorem poly_difference {B : ∀ i, Matrix (Fin (q i).m ⊕ Fin (q i).m) (Fin ((q i).m + (q i).m)) ℚ}
    (hV : Poly Γ V) (hB : Poly Γ B) (gram : Poly Γ fun i => (q i).call.G) :
    Poly Γ fun i => (ratM (V i).1)ᵀ * (q i).call.G * ratM (V i).1 - (B i).toRows₁ᵀ * ratM (q i).G₁ * (B i).toRows₁ := by
  have upper : Poly Γ fun i => (B i).toRows₁ := by poly [toRows₁]
  poly

open Classical in
/-- The columns of `B` in the blocks on which `D` vanishes. -/
private theorem poly_select {B : ∀ i, Matrix (Fin (q i).m ⊕ Fin (q i).m) (Fin ((q i).m + (q i).m)) ℚ}
    {D : ∀ i, Matrix (Fin ((q i).m + (q i).m)) (Fin ((q i).m + (q i).m)) ℚ} (hV : Poly Γ V) (hB : Poly Γ B)
    (hD : Poly Γ D) : Poly Γ fun i => of fun a k =>
      if ∀ j, (V i).2 j = (V i).2 k → ∀ j', (V i).2 j' = (V i).2 k → D i j j' = 0 then B i a k else 0 := by poly

variable (basis : Poly Γ fun i => (q i).basis) (gram : Poly Γ fun i => (q i).call.G)

include basis gram in
private theorem poly_kept (hV : Poly Γ V) : Poly Γ fun i => (q i).kept (q i).basis (q i).call.G (V i) := by
  have vectors : Poly Γ fun i => (q i).basis * ratM (V i).1 := by poly
  have difference := poly_difference hq hV vectors gram
  exact (low_kept hq hV).sized (.const 1) (format_sum hq) (poly_select hq hV vectors difference)

private theorem poly_read {K : ∀ i, Matrix (Fin (q i).m ⊕ Fin (q i).m) (Fin ((q i).m + (q i).m)) ℚ} (hK : Poly Γ K)
    (low : Low Γ K) : Poly Γ fun i => (q i).read (K i) :=
  poly_quotient (poly_G₁ hq).enum_of_matrix (by poly) (poly_G₁ hq).format (by poly [toRows₁]) (by poly [toRows₂])
    (low.sub fun _ _ _ => ⟨_, _, rfl⟩) (low.sub fun _ _ _ => ⟨_, _, rfl⟩)

include basis gram in
/-- The columns that are kept, and the map that is read off them. -/
private theorem feas_read {ans : AllowedAnswers blocksSig} (hV : Poly Γ V) : Feas Γ (fun _ => ans) fun i =>
    (Alg.step [42, 2, 2] ((q i).kept (q i).basis (q i).call.G (V i))).bind fun K =>
      .step [42, 2, 3] ((q i).read K) := by
  refine .bind (.step _ (poly_kept hq basis gram hV)) (.step _ (poly_read hq.weaken .var ?_))
  exact ((low_kept hq hV).le Ctx.Le.refl.ext).sub fun p _ _ => ⟨_, _, congrFun₂ (out_step.1 p.2.2) _ _⟩

/-- The Gram matrix of `𝖬` is computed from the query. -/
theorem poly_callGram : Poly Γ fun i => (q i).gram := poly_gram hq (poly_basis hq) (poly_form hq)

/-- So is the map that is read off blocks. -/
theorem poly_recovered (hV : Poly Γ V) : Poly Γ fun i => (q i).recovered (V i) :=
  poly_read hq (poly_kept hq (poly_basis hq) (poly_callGram hq) hV) (low_kept hq hV)

end ResidueQuery

@[poly] theorem feas_recover {q : Γ.ι → ResidueQuery} (hq : Poly Γ q) (v : ∀ i, (q i).Valid) :
    Feas Γ (fun _ => blocksTask.small c) fun i => recover (q i) := by
  refine .step_share (ResidueQuery.poly_basis hq) fun basis => ?_
  refine .step_share (ResidueQuery.poly_gram hq.weaken basis (ResidueQuery.poly_form hq).weaken) fun gram => ?_
  refine .bind ?_ (ResidueQuery.feas_read hq.weaken⁺ basis.weaken⁺ gram.weaken .var)
  refine Task.feas_ask ?_ fun p => (v p.1.1).call
  exact GramQuery.poly_of (by poly) gram (by poly)

end Pair

/-! ### Remark 42.3 -/

private theorem latA_span {k m : ℕ} (w : Fin k → Fin m → ZMod 2) :
    Submodule.span ℤ (Set.range (Sum.elim (fun i j => (((w i j).cast : ℤ) : ℚ)) fun j => Pi.single j 2)) =
      latA (Submodule.span (ZMod 2) (Set.range w)).toAddSubgroup := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨i | j, rfl⟩
    · exact ⟨fun j => (w i j).cast, mem_preimage.2 (Submodule.subset_span ⟨i, by ext; simp⟩), rfl⟩
    · refine ⟨Pi.single j 2, ?_, by ext; simp [Pi.single_apply]⟩
      simpa [← Pi.single_smul] using smul_mem_preimage (q := 2) _ (Pi.single j 1)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hz
    have h (j) : ((2 : ℕ) : ℤ) ∣ z j - ∑ i, (a i).cast * (w i j).cast :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 (by simpa using congrFun ha j)
    choose u hu using h
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨Sum.elim (fun i => (a i).cast) u, funext fun j => ?_⟩
    simp [Pi.single_apply, sub_eq_iff_eq_add'.1 (hu j), mul_comm]

private theorem near_latA {m : ℕ} {C : Code 2 m} : ZNear 1 (latA C) (integerVectors _) :=
  .of_two_le (latA_bot.ge.trans latA_bot_le) latA_le_std

@[poly] theorem Pair.feas_imageSummands {q : Γ.ι → ImageQuery} (hq : Poly Γ q) (v : ∀ i, (q i).Valid) :
    Feas Γ (fun _ => summandsTask.small c) fun i => imageSummands (q i) := by
  have hG : Poly Γ fun i => (q i).G := by poly
  have hN : Poly Γ fun i => latA (q i).space.toAddSubgroup :=
    .resize_small (.congr (by poly) fun i => latA_span (q i).w) (small_near_std hG (.const 1))
      fun _ => near_latA
  refine .step_share hN fun recorded => Task.feas_ask ?_ fun p => (v p.1).call.1
  exact PairQuery.poly_of (by poly) hG.weaken (poly_std_like hG.weaken) recorded (by poly)

/-! ### Corollary 42.4 -/

namespace Pair

@[poly] theorem FormQuery.poly_units {q : Γ.ι → FormQuery} (hq : Poly Γ q) : Poly Γ fun i => (q i).units :=
  ((Poly.const (1 : ℚ)).matrix_one (poly_G hq).enum_of_matrix).rows.congr fun _ => by
    ext j k
    simp [units, one_apply, Pi.single_apply, eq_comm]

theorem FormQuery.poly_frames {q : Γ.ι → FormQuery} (hq : Poly Γ q) : Poly Γ fun i => (q i).frames := by
  have lattice := poly_std_like (S := fun i => ratM (q i).G) (by poly)
  have units := poly_units hq
  poly [frames]

/-- The query of Corollary 42.4 comes with that for Theorem 31.2 (a) and the input of the circuit. -/
@[instance_reducible] noncomputable instance : InterfaceCode shortSig :=
  .holding shortSig fun q => enc (q.frames, q.frames.prepared)

theorem feas_short {q : Γ.ι → FormQuery} (hq : Poly Γ q) (v : ∀ i, (q i).Valid)
    (call : Poly Γ fun i => ((q i).frames, (q i).frames.prepared)) :
    letI := preparedFrames
    Feas Γ (fun _ => framesTask.small c) fun i => short (q i) :=
  letI := preparedFrames
  .bind (Task.feas_ask call fun i => (v i).frames.1)
    (.step _ (.blocksOf (by poly) .var (fun p => (v p.1).form.map_intCast) fun p => (p.2.2 (v p.1).frames.1).1))

end Pair

/-! ### Corollary 42.6 (a) -/

namespace Codes

section Near
variable {m q a : ℕ} [NeZero q] {S : Matrix (Fin m) (Fin m) ℚ} {X : Submodule ℤ (Fin m → ℚ)}

private theorem near_smul : ZNear (leafCount q) ((q : ℤ) • X) X := by
  refine ⟨q, NeZero.pos q, (lt_two_pow_leafCount q).le, ?_, fun z hz => ⟨z, hz, natCast_zsmul ..⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  exact nsmul_mem (X.smul_mem _ hx) _

private theorem near_div : ZNear (leafCount q) (act ((1 / q : ℚ) • (1 : Matrix (Fin m) (Fin m) ℚ)) X) X := by
  have cancel (x : Fin m → ℚ) : ((1 / q : ℚ) • (1 : Matrix (Fin m) (Fin m) ℚ)) *ᵥ (q • x) = x := by
    simp [← Nat.cast_smul_eq_nsmul ℚ, smul_mulVec, mulVec_smul, smul_smul, NeZero.ne q]
  refine ⟨q, NeZero.pos q, (lt_two_pow_leafCount q).le, ?_, fun z hz => ⟨_, nsmul_mem (nsmul_mem hz q) q, cancel _⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← map_nsmul]
  exact Set.mem_of_eq_of_mem (cancel x) hx

/-- The height of `q L^♯`. -/
private abbrev dualHt (q : ℕ) (S : Matrix (Fin m) (Fin m) ℚ) : ℕ := leafCount q + (4 * leafCount S + leafCount S)

private theorem near_dual (h : S.PosDef) : ZNear (dualHt q S) ((q : ℤ) • Pair.sharp S (integerVectors _))
    (integerVectors _) :=
  near_smul.trans (near_sharp_std h (.inv_of_leafCount _) (.of_leafCount _))

private theorem near_inf (h : S.PosDef) : ZNear (dualHt q S)
    (integerVectors _ ⊓ (q : ℤ) • Pair.sharp S (integerVectors _)) (integerVectors _) :=
  (ZNear.refl.inf (near_dual h)).mono (zero_add _).le

private theorem near_hullLat (h : S.PosDef) : ZNear (leafCount q + dualHt q S) (hullLat q S (integerVectors _))
    (integerVectors _) :=
  near_div.trans (near_inf h)

private theorem ht_basisMat (h : ZNear a X (integerVectors _)) : Ht a (basisMat X) := by
  have fg : (ℤ^m).FG := Submodule.IsLattice.fg (A := ℚ)
  have short j i : |zgen X j i| ≤ 2 ^ a :=
    abs_le_of_qcoord (h.abs_zBasis_le fg (fun _ _ => ⟨_, (inv_mul_eq_div ..).trans (div_one _)⟩) j) i
  obtain ⟨d, pos, le, into, -⟩ := id h
  refine ht_rat.2 ⟨d, pos, le, fun i j => ?_⟩
  rw [basisMat, transpose_apply, of_apply, rankBasis, padRows, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split
  · exact ⟨by simpa [eq_comm] using into _ ((isBasis_zgen (h.fg fg)).mem _) i, short ..⟩
  · exact ⟨⟨0, by simp⟩, by simp⟩

/-- The height of an orthonormal family of integer combinations of the columns of `Y`. -/
private theorem ht_orthonormal {Y : Matrix (Fin m) (Fin m) ℚ} {V : Matrix (Fin m) (Fin m) ℤ} (hS : S.PosDef)
    (hY : Ht a Y) (unit : (Y * ratM V)ᵀ * S * (Y * ratM V) = 1) : Ht (a + 4 * leafCount S) (Y * ratM V) := by
  obtain ⟨d, pos, le, entries⟩ := ht_rat.1 hY
  choose Z hZ using fun j k => (entries j k).1
  refine ht_rat.2 ⟨d, pos, le.trans (Nat.pow_le_pow_right two_pos le_self_add), fun j k =>
    ⟨⟨∑ l, Z j l * V l k, by simp [mul_apply, Finset.mul_sum, ← mul_assoc, hZ, ratM]⟩, ?_⟩⟩
  have column : quad S ((Y * ratM V).col k) = 1 := by
    rw [← one_apply_eq (α := ℚ) k, ← unit, Matrix.mul_assoc]
    rfl
  exact ((Ht.inv_of_leafCount S).abs_le_of_quad_le (g := 0) hS column.le j).trans
    (pow_le_pow_right₀ one_le_two le_add_self)

/-- The height of an orthonormal basis of the hull lattice. -/
private abbrev frameHt (q : ℕ) (S : Matrix (Fin m) (Fin m) ℚ) : ℕ := leafCount q + dualHt q S + 4 * leafCount S

private theorem stringMat_le (P : Matrix (Fin m) (Fin m) (ZMod q)) (x y) : stringMat P x y ≤ q := by
  rw [stringMat, of_apply]
  cases string P _ _
  exacts [Nat.zero_le _, ZMod.val_lt _]

end Near

private theorem sure_reduce {ans} {x : LipQuery} [NeZero x.q] (v : x.Valid) : (reduce x).Sure ans fun o => ∀ d ∈ o,
    (Ht (frameHt x.q x.G') d.1.1 ∧ Ht (frameHt x.q x.G + leafCount x.G + x.m) d.1.2) ∧
      (∀ j k, d.2.1 j k ≤ x.q) ∧ ∀ j k, d.2.2 j k ≤ x.q := by
  walk [reduce, frame]
  rename_i tested
  rintro _ ⟨⟩
  obtain ⟨unit, unit', -⟩ := (@decide_eq_true_iff _ (_)).1 tested
  refine ⟨⟨ht_orthonormal v.posDef' (ht_basisMat (near_hullLat v.posDef')) unit', ?_⟩, stringMat_le _,
    stringMat_le _⟩
  rw [inv_eq_left_inv unit]
  exact (ht_orthonormal v.posDef (ht_basisMat (near_hullLat v.posDef)) unit).transpose.mul' (.of_leafCount _)

variable {m q : Γ.ι → ℕ} {S B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ} {ε : Γ.ι → ℚ}

/-- The parts of the columns of `B`. -/
private theorem poly_parts {L K : ∀ i, Submodule ℤ (Fin (m i) → ℚ)} (hL : Poly Γ L) (hK : Poly Γ K) (hB : Poly Γ B) :
    Poly Γ fun i j => part (L i) (K i) ((B i).col j) := by
  have zero : Poly Γ fun i => (0 : Fin (m i) → ℚ) := .pi_zero hB.enum_of_matrix (.const 0)
  have left := Poly.zgen hL
  have generators := left.fin_append (Poly.zgen hK)
  refine .lam hB.enum_of_matrix ?_
  enter j hj mem
  have solution := Poly.intSolve generators (hB.col hj)
  exact zero.latPoint_fin left (by poly)

section
variable (hq : Poly Γ q) (hS : Poly Γ S) (h : ∀ i, (S i).PosDef)
include hq hS

private theorem bd_dualHt : PBd Γ fun i => dualHt (q i) (S i) := by poly

include h

private theorem poly_dual [∀ i, NeZero (q i)] : Poly Γ fun i => scaledDual (q i) (S i) :=
  .resize_small (by poly) (small_near_std hS (bd_dualHt hq hS)) fun i => near_dual (h i)

variable [∀ i, NeZero (q i)] (dual : Poly Γ fun i => scaledDual (q i) (S i))
include dual

private theorem poly_hullLat : Poly Γ fun i => hullLat (q i) (S i) (integerVectors _) := by
  have meet : Poly Γ fun i => integerVectors _ ⊓ (q i : ℤ) • Pair.sharp (S i) (integerVectors _) :=
    .resize_small (by poly) (small_near_std hS (bd_dualHt hq hS)) fun i => near_inf (h i)
  exact .resize_small (by poly [hullOf]) (small_near_std hS (hq.leafCount.add (bd_dualHt hq hS)))
    fun i => near_hullLat (h i)

omit dual in
private theorem feas_frame (hull : Poly Γ fun i => hullLat (q i) (S i) (integerVectors _)) (hε : Poly Γ ε)
    (v : ∀ i, blocksTask.Valid (hullCall (q i) (S i) (ε i))) :
    Feas Γ (fun _ => blocksTask.small c) fun i => frame (S i) (hullLat (q i) (S i) (integerVectors _)) (ε i) := by
  have rank := hS.enum_of_matrix.card_bd
  have low : Low Γ fun i => basisMat (hullLat (q i) (S i) (integerVectors _)) :=
    ⟨_, hq.leafCount.add (bd_dualHt hq hS), fun i => ht_basisMat (near_hullLat (h i))⟩
  have basis : Poly Γ fun i => basisMat (hullLat (q i) (S i) (integerVectors _)) :=
    low.resize_like (.const 1) hS (by poly [basisMat])
  keep basis
  have gram := ((low.transpose.mul (.of_poly hS) rank).mul low rank).resize_like (.const 1) hS (by poly)
  refine .bind (Task.feas_ask (gram.share ?_) v) (.step _ ?_)
  · keep gram
    poly
  exact ((low.le Ctx.Le.refl.ext).mul (Low.of_poly Poly.var.fst).intCast rank.weaken).resize_like (.const 1)
    hS.weaken (by poly)

omit h in
private theorem poly_projMat (hB : Poly Γ B) (inverse : Poly Γ fun i => (B i)⁻¹) :
    Poly Γ fun i => projMat (q i) (scaledDual (q i) (S i)) (B i) (B i)⁻¹ := by
  have hm := hS.enum_of_matrix
  have parts := poly_parts (poly_std hm) dual hB
  have coords : Poly Γ fun i j => (B i)⁻¹ *ᵥ part (integerVectors _) (scaledDual (q i) (S i)) ((B i).col j) :=
    parts.fun_map (φ := fun i y => (B i)⁻¹ *ᵥ y) (.mulVec (.const 1) inverse.weaken .var)
  refine .resize_shape (.let_ (f := fun i (y : Fin (m i) → Fin (m i) → ℚ) =>
    of fun j k => ((y k j).num : ZMod (q i))) coords ?_) hS (.zmod hq) fun _ _ _ => trivial
  poly

end

@[poly] private theorem poly_stringMat [∀ i, NeZero (q i)] {P : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (ZMod (q i))}
    (hq : Poly Γ q) (hP : Poly Γ P) : Poly Γ fun i => stringMat (P i) := by
  have side : PBd Γ fun i => m i * 2 := by poly
  exact .resize_small (by poly [stringMat, string]) (.finPi side (.finPi side (.nat_le hq))) fun i => stringMat_le _

@[poly] theorem feas_reduce {x : Γ.ι → LipQuery} (hx : Poly Γ x) (v : ∀ i, (x i).Valid) :
    Feas Γ (fun _ => blocksTask.small c) fun i => reduce (x i) := by
  have z (i) : NeZero (x i).q := ⟨by have := (v i).two_le; omega⟩
  have first i : blocksTask.Valid (hullCall (x i).q (x i).G ((x i).ε / 2)) :=
    valid_hullCall (v i).pos (v i).posDef (v i).eps.half
  have second i : blocksTask.Valid (hullCall (x i).q (x i).G' ((x i).ε / 2)) :=
    valid_hullCall (v i).pos (v i).posDef' (v i).eps.half
  have hG : Poly Γ fun i => (x i).G := by poly
  have basis : PBd Γ fun i => frameHt (x i).q (x i).G' := by poly
  have dualBasis : PBd Γ fun i => frameHt (x i).q (x i).G + leafCount (x i).G + (x i).m := by poly
  have side : PBd Γ fun i => (x i).m * 2 := by poly
  have strings := Small.finPi side (.finPi side (.nat_le (by poly : Poly Γ fun i => (x i).q)))
  have bases := (Small.like hG (.rat basis basis) (.cells hG)).prod (.like hG (.rat dualBasis dualBasis) (.cells hG))
  refine .resize_sure ?_ (bases.prod (strings.prod strings)).option fun i o out d hd => ?_
  swap
  · obtain ⟨⟨left, right⟩, rest⟩ := sure_reduce (v i) o out d hd
    exact ⟨⟨fun j k => ⟨left.den_le j k, left.abs_le j k⟩, fun j k => ⟨right.den_le j k, right.abs_le j k⟩⟩, rest⟩
  have hq : Poly Γ fun i => (x i).q := by poly
  have hG' : Poly Γ fun i => (x i).G' := by poly
  have hε : Poly Γ fun i => (x i).ε / 2 := by poly
  have fg i : (hullLat (x i).q (x i).G' (integerVectors _)).FG :=
    (near_hullLat (v i).posDef').fg (Submodule.IsLattice.fg (A := ℚ))
  have fg' i : (integerVectors _ ⊔ scaledDual (x i).q (x i).G').FG :=
    .sup Submodule.IsLattice.fg (fg_zsmul (isLattice_sharp (v i).posDef').fg)
  simp only [reduce, bind_eq]
  keep K := poly_dual hq hG fun i => (v i).posDef
  keep Y := poly_hullLat hq hG (fun i => (v i).posDef) K
  refine .bind (feas_frame hq hG (fun i => (v i).posDef) Y hε first) ?_
  enter B hB out
  keep inverse := hB.matrix_inv
  keep P := poly_projMat hq hG K hB inverse
  keep K' := poly_dual hq hG' fun i => (v i).posDef'
  keep Y' := poly_hullLat hq hG' (fun i => (v i).posDef') K'
  refine .bind (feas_frame hq hG' (fun i => (v i).posDef') Y' hε second) ?_
  enter B' hB' out'
  refine .bind (.step _ (by poly)) (.ite (by poly) ?_ (.pure (by poly)))
  enter test hTest tested, passed
  keep inverse' := hB'.matrix_inv
  keep P' := poly_projMat hq hG' K' hB' inverse'
  poly

end Codes

end

/-! ## Steps and quantum space -/

open QL.Iso (T)
open QL.Pair QL.Codes

/-- The number in which the time of Babai's algorithm is polynomial, for `I = {1, …, m} × {±1}`. -/
@[expose] def Codes.babaiTime (m : ℕ) : ℕ := 2 ^ (136 + 4096 * m.log2 * Crypto.bitLen (m * 2 * (m * 2)) ^ 6)

theorem Codes.binLen_le_three {m : ℕ} (small : m ≤ 1) : Crypto.bitLen (m * 2 * (m * 2)) ≤ 3 :=
  (Crypto.bitLen_eq_max _).trans_le (max_le (by decide) (Nat.size_le.2 (by nlinarith)))

/-- For `m ≤ 1` the set `I × I` has at most four points, and `5 * 3 ^ 3 ≤ 136`. -/
private theorem effort_le_babaiTime (m : ℕ) : Bab16.effort (m * 2 * (m * 2)) ≤ babaiTime m := by
  refine Nat.pow_le_pow_right two_pos ?_
  obtain small | two := le_or_gt m 1
  · have points : Bab16.reach (m * 2 * (m * 2)) ≤ 5 := (min_le_right ..).trans (by nlinarith)
    exact le_add_right ((Nat.mul_le_mul points (Nat.pow_le_pow_left (binLen_le_three small) 3)).trans (by decide))
  · have one : 1 ≤ m.log2 := (Nat.le_log2 (by omega)).2 two
    calc _ ≤ 4096 * 1 * Crypto.bitLen (m * 2 * (m * 2)) ^ 6 :=
          (Nat.mul_le_mul_right _ (min_le_left ..)).trans_eq (by rw [Bab16.testSize]; ring)
      _ ≤ _ := le_add_left (by gcongr)

set_option linter.auxLemma false in
private theorem brisk_conclude {Γ : Ctx} {m : Γ.ι → ℕ} {o : ∀ i, Option (Reduced (m i))}
    (hm : PolyU Γ m) (ho : Poly Γ o) (room : PBd Γ fun i => babaiTime (m i)) :
    Brisk Γ (fun _ => ⊤) fun i => conclude (o i) := by
  delta conclude conclude.match_1
  refine .optionCases ho (.pure .none) (.bind (Bab16.briskCosts_graphIso (ok := ⊤) (w := 0) (n := 0)
    (.fin (hm.weaken.un_mul (.un_const 2))) Poly.var.snd.fst.rows Poly.var.snd.snd.rows ?_).brisk (.step _ ?_))
  · exact room.weaken.of_le fun _ => by simpa using effort_le_babaiTime _
  · poly [Reduced.map, signedOf]

namespace Sharp.Circuits

variable [Lagrange.Program] (𝒞 : Circuits)

section
open Five
variable {𝒞}

theorem via_recover : 𝒞.Via calls.recover 𝒞.recover := via_decompose.answeredBy _
theorem via_image : 𝒞.Via calls.image 𝒞.image := via_summands.answeredBy _
omit [Lagrange.Program] in
theorem via_short : 𝒞.Via calls.short 𝒞.short := via_frames.answeredBy _

end

/-- Corollary 42.6 (a), up to the two strings. -/
@[expose] noncomputable def reduce (x : LipQuery) : Alg runSig (reduceSig.Answer x) :=
  (Codes.reduce x).subst 𝒞.decompose

/-- The algorithm is the part up to the strings, then the last part. -/
theorem lip_eq (x : LipQuery) :
    𝒞.lip x = (𝒞.reduce x).bind fun o => (conclude o).compute :=
  congrArg _ (funext fun _ => subst_compute _)

/-- The algorithm of Corollary 42.6 (a) keeps its promise. It consists of a part with the bounds `T_m` and `T₁` and a
classical part, whose time is polynomial in the time of Babai's algorithm. -/
structure SolvesLip : Prop where
  implements : lipTask.Implements runLaws.ans runLaws 𝒞.lip
  quantum : ∀ {Γ : Ctx} {x : Γ.ι → LipQuery}, Poly Γ x → (∀ i, (x i).Valid) →
    Timed Γ runAll (fun i => 𝒞.reduce (x i)) (fun i => T 0 (x i).m (x i).m 1) fun i => T 0 1 (x i).m 1
  classical : ∀ {Γ : Ctx} {m : Γ.ι → ℕ} {o : ∀ i, Option (Reduced (m i))},
    PolyU Γ m → Poly Γ o → PBd Γ (fun i => babaiTime (m i)) → Brisk Γ (fun _ => ⊤) fun i => conclude (o i)

namespace SolvesLip

variable {𝒞} (h : 𝒞.SolvesLip) {Γ : Ctx}
include h

/-- The promise, in terms of the result of the first part: every output, … -/
theorem sure_found {x : LipQuery} (v : x.Valid) :
    (𝒞.reduce x).Sure runLaws.ans fun o => lipTask.Ok x (found o) := fun o out =>
  h.implements.sure x v _ (𝒞.lip_eq x ▸ ⟨o, out, (out_conclude o).2 rfl⟩)

/-- … and the probability of a wrong "none". -/
theorem prob_found {x : LipQuery} (v : x.Valid) :
    (𝒞.reduce x).prob runLaws (fun o => ¬lipTask.Good x (found o)) ≤ .ofReal x.ε := by
  have bound := h.implements.prob x v
  rw [𝒞.lip_eq, prob_bind] at bound
  simp only [prob_def, wp_conclude] at bound
  exact bound

end SolvesLip

namespace Good

omit [Lagrange.Program] in
private theorem asks_reduce {x : LipQuery} (v : x.Valid) :
    (Codes.reduce x).Asks blocksTask.ans fun g => blocksTask.Valid g ∧ g.m = x.m := by
  have : NeZero x.q := ⟨by have := v.two_le; omega⟩
  refine (Codes.asks_reduce x).mono ?_
  rintro _ (rfl | rfl)
  exacts [⟨valid_hullCall v.pos v.posDef v.eps.half, rfl⟩, ⟨valid_hullCall v.pos v.posDef' v.eps.half, rfl⟩]

variable {𝒞} (h : 𝒞.Good)
include h

/-- Remark 42.2, with steps and space. -/
theorem solves_recover :
    residueTask.Solves 𝒞.recover (fun q => T 0 (2 * q.m) (2 * q.m) 1) fun q => T 0 1 (2 * q.m) 1 :=
  of_calls 1 h.solves_decompose implements_recover (fun _ => feas_recover ⟨.inp, .sz⟩ Subtype.property)
    (fun _ _ => call_le fun _ => zero_le)
    (fun q v => (asks_recover q).mono fun _ e => e ▸ ⟨v.call, by rw [two_mul], by rw [two_mul]⟩) fun _ v => v.eps

/-- Remark 42.3, with steps and space. -/
theorem solves_image : imageTask.Solves 𝒞.image (fun q => T 0 q.k q.m 1) fun q => T 0 1 q.m 1 :=
  of_calls 1 h.solves_summands implements_imageSummands (fun _ => feas_imageSummands ⟨.inp, .sz⟩ Subtype.property)
    (fun _ _ => call_le fun _ => zero_le) (fun _ v => .step_bind <| .ask ⟨v.call.1, by rw [v.call.2], le_rfl⟩)
      fun _ v => v.eps

/-- Corollary 42.4, with steps and space. -/
theorem solves_short : ∃ᵈ C : ℕ, shortTask.Solves 𝒞.short (fun q => shortSteps C q.m q.g 1) fun _ => 1 := by
  let := preparedFrames
  obtain ⟨C, frames⟩ := solves_preparedFrames h.split
  have both : Poly (.asked shortSig shortTask.Valid) fun q => (q.1, q.1.frames, q.1.frames.prepared) := ⟨.inp, .sz⟩
  refine ⟨C, of_calls 1 frames implements_short (fun _ => feas_short both.fst Subtype.property both.snd)
    (fun _ _ => call_le fun _ => zero_le) (fun q v => (asks_short q).mono ?_) fun _ v => v.eps⟩
  rintro _ rfl
  refine ⟨v.frames.1, ?_, le_rfl⟩
  rw [v.frames.2]
  exact framesSteps_le (le_max_left ..) v.pos (mod_cast v.one_le_g)

/-- Corollary 42.6 (a). -/
theorem solves_lip : 𝒞.SolvesLip where
  implements := implements_lip.subst h.solves_decompose.refines fun _ v =>
    asks_lip ((asks_reduce v).mono fun _ => And.left)
  quantum hx valid := h.solves_decompose.served.subst (fun _ _ _ => Task.ans_of_small)
    (fun _ => feas_reduce hx valid) (.const 2)
    (fun _ => call_le fun _ => call_le fun _ => by
      simp only [bind_eq, wp_bind, wp_step, wp_ite]
      split <;> exact zero_le) (.const 1)
    fun i => (asks_reduce (valid i)).mono fun _ call => ⟨call.1, by simp [call.2], by simp [call.2]⟩
  classical := brisk_conclude

end Good

end Sharp.Circuits

end QL
