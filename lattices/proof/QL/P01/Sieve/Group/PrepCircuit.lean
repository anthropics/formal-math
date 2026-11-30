/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Sieve.Group.Prep
public import QL.P01.Sieve.Group.PolyGamma
public import QL.P01.Pair.Prepare.Store
import QL.Data.Height.Integer
import QL.Lattice.Reduce.Gram.FullRank
import QL.Data.Sizes.Rules
import QL.P01.Pair.Poly
import QL.Quantum.Built.Prepare.KleinOp
import QL.Analysis.Operator.Form

/-! # Preparation of the class state: the circuit of Proposition 3.8, and the controlled action of `Γ` -/

public section

namespace QL

open Matrix Sieve F2 Pair

/-! ## The classical maps: heights and polynomial time -/

/-- The lattice `2^κ J` contains `2^κ det(G) J^♯`. -/
private theorem hnf_modulus_mem {r κ : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} (hG : Matrix.PosDef G) (a b) :
    hnf ((2 : ℤ) ^ κ • G) a b ∈ Set.Icc 0 (2 ^ κ * G.det) := by
  have ind := linearIndependent_modulus (κ := κ) hG
  refine (isHNF_hnf ind).entry_mem (mul_pos (by positivity) hG.det_pos) (fun z => ?_) a b
  refine (rowSpan_hnf ind).ge (Matrix.mem_span_row.2 ⟨z ᵥ* G.adjugate, ?_⟩)
  rw [vecMul_vecMul, Matrix.mul_smul, adjugate_mul, smul_smul, vecMul_smul, vecMul_one]

/-- The numbers `α_i` have the denominators of `M` and lie below `2^κ`. -/
private theorem Ht.centered {r ν κ m : ℕ} {M : Matrix (Fin r) (Fin r) ℚ} (h : Ht m M) (n : Fin ν → Fin r → ℤ) :
    Ht (m + κ) (of fun j i => centered (2 ^ κ) ((M *ᵥ ratV (n j)) i)) := by
  obtain ⟨d, pos, le, tame⟩ := ht_iff.1 h
  refine ht_rat.2 ⟨d, pos, le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right ..)), fun j i => ⟨?_, ?_⟩⟩
  · have product : Den d ((M *ᵥ ratV (n j)) i) :=
      .sum (s := .univ) (f := fun k => M i k * n j k) fun k _ => by
        simpa using (tame i k).den.mul (Den.intCast (d := 1) (n j k))
    refine product.sub ?_
    exact_mod_cast Den.intCast (R := ℚ) (2 ^ κ * ⌈(M *ᵥ ratV (n j)) i / 2 ^ κ - 1 / 2⌉)
  · generalize hx : (M *ᵥ ratV (n j)) i = x
    have modulus : (0 : ℚ) < 2 ^ κ := by positivity
    have lower := Int.le_ceil (x / 2 ^ κ - 1 / 2)
    have upper := (Int.ceil_lt_add_one (x / 2 ^ κ - 1 / 2)).le
    rw [sub_le_iff_le_add, div_le_iff₀ modulus] at lower
    rw [← sub_le_iff_le_add, le_sub_iff_add_le, le_div_iff₀ modulus] at upper
    refine le_trans (b := 2 ^ κ) (_root_.abs_le.2 ?_) (pow_le_pow_right₀ one_le_two (Nat.le_add_left ..))
    simp only [of_apply, hx, Sieve.centered]
    constructor <;> linarith

section
variable {Γ : Ctx} {r ν κ d : Γ.ι → ℕ} {R : Γ.ι → ℚ} {G W : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ}

/-- The matrix of `1 + 2X` in the dual basis. -/
private theorem Poly.gamma_matrix {x : ∀ i, Gamma (G i) (κ i)} (hr : PolyU Γ r) (hG : Poly Γ G) (hx : Poly Γ x) :
    Poly Γ fun i => 1 + 2 • (G i * (x i).lift) := by
  have product := (const 1).matrix_mul (.fin hr) hG hx.gamma_lift
  simp only [two_smul]
  poly

private theorem Low.ratInv (hG : Poly Γ G) : Low Γ fun i => (ratM (G i))⁻¹ :=
  ⟨_, hG.leafCount, fun _ => IntMatrix.ht_inv _⟩

variable (hr : PolyU Γ r) (hG : Poly Γ G) (form : ∀ i, Matrix.PosDef (G i)) (hκ : PolyU Γ κ)
include hr hG

private theorem Poly.ratInv : Poly Γ fun i => (ratM (G i))⁻¹ :=
  (Low.ratInv hG).resize (.const 1) (.fin hr) (.fin hr) (hG.matrix_intCast.matrix_inv (.const 1) (.fin hr))

variable (inverse : Poly Γ fun i => (ratM (G i))⁻¹)

include inverse in
private theorem Poly.dualRows (hW : Poly Γ W) (low : Low Γ W) : Poly Γ fun i => dualRows (G i) (W i) :=
  ((low.intCast.mul (Low.ratInv hG).transpose (by simpa using hr.bd)).resize (.const 1) (.fin hr) (.fin hr)
    ((const 1).mul_transpose₂ hW.matrix_intCast inverse (.fin hr) (.fin hr))).congr
      fun i => Matrix.ext fun j _ => dotProduct_comm (QL.ratV (W i j)) _

include form

omit hr in
private theorem Low.inv_gram_one :
    Low Γ fun i => (gramOn (ratM (G i)).bilin (Pair.dualRows (G i) (1 : Matrix (Fin (r i)) _ ℤ)))⁻¹ := by
  have inverse i : (ratM (G i))⁻¹⁻¹ = ratM (G i) := nonsing_inv_nonsing_inv _ (form i).map_intCast.isUnit_det
  simpa [gram_dualRows (form _), inverse] using! (Low.of_poly hG).intCast (R := fun _ => ℚ)

include hκ

omit hr in
private theorem Low.modulus : Low Γ fun i => QL.hnf ((2 : ℤ) ^ κ i • G i) := by
  refine .of_int (hκ.bd.add ((Poly.const 1).det hG).leafCount) fun i a b => ?_
  obtain ⟨nonneg, le⟩ := hnf_modulus_mem (κ := κ i) (form i) a b
  grw [abs_of_nonneg nonneg, le, le_abs_self (G i).det, abs_le_of_leafCount le_rfl, pow_add]

theorem Poly.modulus : Poly Γ fun i => levelForm (G i) (κ i) :=
  (Low.modulus hG form hκ).resize (.const 1) (.fin hr) (.fin hr)
    (.hnf (.fin hr) (((const 2).int_pow hκ).smul_matrix hG) (.fin hr))

omit hr hκ in
/-- The coordinates of `y` in the dual basis are the entries of `G y`. -/
private theorem Poly.rep_level (modulus : Poly Γ fun i => levelForm (G i) (κ i)) {y : ∀ i, dualLat (G i)}
    (hy : Poly Γ fun i => (y i : Fin (r i) → ℚ)) : Poly Γ fun i => (level (form i) (κ i) (y i)).rep :=
  have coords : Poly Γ fun i j => ((ratM (G i) *ᵥ y i) j).num :=
    ((const 1).mulVec hG.matrix_intCast hy).fun_map (φ := fun _ => Rat.num) var.rat_num
  (modulus.reduceByRows coords).congr fun i => classRep_coords (form i) (y i)

omit hr in
theorem Small.classRep : Small Γ (fun _ => ℤ) fun i c => ∃ (a : Cls (G i) (κ i)) (j : Fin (r i)), c = a.rep j := by
  obtain ⟨_, hm, entries⟩ := Low.modulus hG form hκ
  refine (Small.int_abs_le_two_pow hm).mono ?_
  rintro i _ ⟨a, j, rfl⟩
  obtain ⟨nonneg, lt⟩ := Cls.rep_mem (form i) a j
  exact (abs_of_nonneg nonneg).trans_le (lt.le.trans ((le_abs_self _).trans (ht_int.1 (entries i) j j)))

omit form in
include inverse in
/-- The numbers `α_ij` and the vectors `y'_j`. -/
private theorem Poly.readings (hW : Poly Γ W) (hD : Poly Γ fun i => (ratM (W i))⁻¹) (hν : PolyU Γ ν)
    {s : ∀ i, Str (r i) (ν i)} (hs : Poly Γ s) :
    Poly Γ fun i => readings (W i) (ratM (G i))⁻¹ (ratM (W i))⁻¹ (κ i) (s i) := by
  have sums := (const 1).matrix_mul (.fin hr) (.transpose (.fin hν) hs.snd.snd.snd) hs.fst.matrix_of
  let n i j := ∑ l, (s i).2.2.2 l j • (s i).1 l
  have eq i : (s i).2.2.2ᵀ * of (s i).1 = of (n i) := by
    ext j c
    simp [n, mul_apply]
  simp only [eq] at sums
  have card : PBd Γ fun i => Fintype.card (Fin (r i)) := by simpa using hr.bd
  have lowM := (Low.of_poly hW).intCast.mul (.ratInv hG) card
  have hM : Poly Γ fun i => ratM (W i) * (ratM (G i))⁻¹ :=
    lowM.resize (.const 1) (.fin hr) (.fin hr) ((const 1).matrix_mul (.fin hr) hW.matrix_intCast inverse (.fin hr))
  have products := (const 1).mul_transpose₂ sums.matrix_intCast hM
  let α i := of fun j a => centered (2 ^ κ i) (((ratM (W i) * (ratM (G i))⁻¹) *ᵥ QL.ratV (n i j)) a)
  have modulus := (const 2).rat_pow hκ
  have lowα : Low Γ α := lowM.elim fun _ h => ⟨_, h.1.add hκ.bd, fun i => (h.2 i).centered (n i)⟩
  have hα : Poly Γ α := lowα.resize (const 1) (.fin hν) (.fin hr)
    ((products.matrix_map (φ := fun i => centered (2 ^ κ i)) (by poly [centered])).congr fun i =>
      Matrix.ext fun j a => congrArg (centered _) (dotProduct_comm (QL.ratV (n i j)) _))
  have both : Poly Γ fun i => ((α i).row, (α i * (ratM (W i))⁻¹ᵀ).row) :=
    hα.rows.mk ((lowα.mul (Low.ratInv hW).transpose card).resize (const 1) (.fin hν) (.fin hr)
      ((const 1).mul_transpose₂ hα hD (.fin hν) (.fin hr))).rows
  refine both.congr fun i => ?_
  simp only [Sieve.readings, mulVec_mulVec]
  exact Prod.ext rfl (funext fun j => funext fun c => dotProduct_comm (α i j) ((ratM (W i))⁻¹ c))

omit hκ in
private theorem Poly.forall_mem_dualLat {y : ∀ i, Fin (ν i) → Fin (r i) → ℚ} (hy : Poly Γ y) :
    Poly Γ fun i => ∀ j, y i j ∈ dualLat (G i) := by
  have indices := PolyEnum.fin hr
  have hν := hy.enum_of_fun
  have integral : Poly Γ fun i => ∀ j c, ((ratM (G i) *ᵥ y i j) c).den = 1 := by poly
  exact integral.congr_iff fun i => forall_congr' fun j => (mem_dualLat_iff_den (form i)).symm

variable (hW : Poly Γ W) (hR : Poly Γ R) (short : ∀ i, IsShortDual (G i) (W i) (R i))
include hR short

omit hκ in
/-- The coordinates of the `v_i` are small, as these vectors have norm at most `(r R)^(1/2)`. -/
private theorem Low.shortBasis : Low Γ fun i => basisOfFullRank (ratM (G i))⁻¹ (W i) := by
  have bound : Brief Γ fun i => r i * R i := by poly
  obtain ⟨a, ha, le⟩ := exists_coord_le (.inv_gram_one hG form) bound (form · |>.map_intCast)
    fun i => (isBasis_dualRows_one (form i)).indep
  refine .of_int ha fun i k => le i _ ?_
  have basis := abs_gram_basisOfFullRank_le (form i).map_intCast.inv (short i).det_ne (short i).short k k
  rw [latPoint_dualRows_one]
  exact ((form i).bilin_ofDual ..).trans_le ((le_abs_self _).trans basis)

variable (basis : Poly Γ fun i => QL.basisOfFullRank (ratM (G i))⁻¹ (W i))
include inverse basis

theorem Sieve.fast_scheme (modulus : Poly Γ fun i => levelForm (G i) (κ i)) (hd : PolyU Γ d) :
    Scheme.Fast Γ fun i => scheme (form i) (W i) (R i) (d i) (κ i) :=
  have hν : PolyU Γ fun i => 4 * r i * d i := .resize_un (by poly) (by poly [hr.bd, hd.bd])
  let tuples := Γ.ext (fun i => Fin (r i) → Fin (r i) → ℚ) fun i y => ∀ k, y k ∈ dualLat (G i)
  have tuple : Poly tuples fun p => p.2.1 := .var
  { S := hG.matrix_intCast
    Ω := .nil
    star := poly_radius hr.toPoly hd.toPoly (by poly)
    rank := hr
    ν := hν
    e := .dualRows hr hG inverse basis (.shortBasis hr hG form hR short)
    base := inverse.rows.congr fun i => funext fun k => funext fun l => by
      simpa [dualRows, mulVec, dotProduct, one_apply, ratM] using (form i).map_intCast.inv.isSymm.apply l k
    baseForm := inverse.congr fun i => by simp [gram_dualRows (form i)]
    lowBase := (Low.ratInv hG).sub fun i j k => ⟨k, j, by simp [dualRows, mulVec, dotProduct, one_apply, ratM]⟩
    lowInv := .inv_gram_one hG form
    codes := .lam (.fin hr.weaken)
      (.rep_level hG.weaken⁺ (fun _ => form _) modulus.weaken⁺ (tuple.weaken.app .var))
    small := .classRep hG form hκ
    mem i l j := by
      simp only [Sieve.recover]
      split_ifs with mem
      exacts [mem j, zero_mem _]
    basis i := (shortDual_spec (form i) (short i)).1
    basis' i := isBasis_dualRows_one (form i) }

include hW in
/-- `F'` on the register, with its intermediate results. -/
private theorem Poly.ofStore (modulus : Poly Γ fun i => levelForm (G i) (κ i)) (hD : Poly Γ fun i => (ratM (W i))⁻¹)
    (hd : PolyU Γ d) : Poly (Γ.all fun i => (ok_scheme (form i) (W i) (R i) (d i) (κ i)).Store) fun p =>
      ((Scheme.Ok.toStr p.2.1).elim 0 (Sieve.readings (W p.1) (ratM (G p.1))⁻¹ (ratM (W p.1))⁻¹ (κ p.1)),
        Scheme.Ok.ofStore p.2.1) := by
  classical
  have F := fast_scheme hr hG form hκ inverse hR short basis modulus hd
  have zero := pi_zero (.fin F.ν) (pi_zero (.fin hr) (const (0 : ℚ)))
  have steps : Poly (Γ.all fun i => (ok_scheme (form i) (W i) (R i) (d i) (κ i)).Store) fun p =>
      (Scheme.Ok.toStr p.2.1).elim 0 (Sieve.readings (W p.1) (ratM (G p.1))⁻¹ (ratM (W p.1))⁻¹ (κ p.1)) :=
    Scheme.Fast.string.option_elim (zero.mk zero).weaken.weakenSub
      (readings hr.weaken⁺ hG.weaken⁺ hκ.weaken⁺ inverse.weaken⁺ hW.weaken⁺ hD.weaken⁺ F.ν.weaken⁺ var)
  exact steps.share fun held => held.mk ((ite' (forall_mem_dualLat hr.weaken⁺ hG.weaken⁺ (fun _ => form _) held.snd)
    held.snd zero.weaken⁺).congr fun p => ite_readings (form _) _)

end

section
variable {Γ : Ctx} {r β d κ w : Γ.ι → ℕ} {R ε : Γ.ι → ℚ} {G W : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ}
  (h : ∀ i, PrepInput (β i) (R i) (d i) (ε i) (G i) (W i))
  (F : Scheme.Fast Γ fun i => scheme (h i).form (W i) (R i) (d i) (κ i))
include F

omit F in
private theorem parts_eq_parts (i) (z) : PrepInput.parts (G i) (W i) (R i) (d i) z =
    (ok_scheme (h i).form (W i) (R i) (d i) (κ i)).parts (of z * basisOfFullRank (ratM (G i))⁻¹ (W i)).row ∧
    (ok_scheme (h i).form (W i) (R i) (d i) (κ i)).forward z = (ok_scheme (h i).form (W i) (R i) (d i) (κ i)).toStore
      ((ok_scheme (h i).form _ _ _ _).tuple (of z * basisOfFullRank (ratM (G i))⁻¹ (W i)).row) := by
  have tuple : (ok_scheme (h i).form (W i) (R i) (d i) (κ i)).tuple (of z * basisOfFullRank (ratM (G i))⁻¹ (W i)).row =
      dualTuple (h i).form (of z * basisOfFullRank (ratM (G i))⁻¹ (W i))ᵀ :=
    funext fun j => Subtype.ext (latPoint_dualRows_one _)
  rw [Scheme.Ok.parts, Scheme.Ok.forward, tuple, (h i).vec_eq]
  exact ⟨(h i).parts_eq _ z, rfl⟩

/-- `(T_Y, B_Y)`, from the coordinates of `Y` in the basis `(v_i)`, by way of those in the dual basis. -/
private theorem Poly.parts (basis : Poly Γ fun i => QL.basisOfFullRank (ratM (G i))⁻¹ (W i)) {A : Γ.ι → Type}
    [∀ i, Enc (A i)] {s : ∀ i, Samples (4 * r i * d i) (r i) (w i) (A i)} (hs : Poly Γ s) :
    Poly Γ fun i => PrepInput.parts (G i) (W i) (R i) (d i) (s i).coords := by
  have coords : Poly Γ fun i => of (s i).coords := by poly [Samples.coords]
  have rank := PolyEnum.fin F.rank
  have dual := (const 1).matrix_mul rank coords basis
  exact (F.parts F.baseForm dual.rows).congr fun i => (parts_eq_parts h i _).1.symm

/-- `F(Y)`, from this pair. -/
private theorem Poly.ofParts {x : ∀ i, PrepInput.Parts (G i) (W i) (R i) (d i)} (hx : Poly Γ x) :
    Poly Γ fun i => (h i).ofParts (κ i) (x i) :=
  have held : Poly Γ fun i => (x i).1 := hx.of_enc fun _ => rfl
  (F.toStore_of_parts (held.congr fun i => (x i).2.choose_spec.trans (parts_eq_parts h i _).1)).congr
    fun i => (parts_eq_parts h i _).2.symm

end

/-- `Δ(x)` on the register: the matrix of `1 + 2X` is formed once and applied to each of the `r` classes. -/
private theorem Poly.toAut_smul {Γ : Ctx} {r ν k : Γ.ι → ℕ} {G W : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ}
    {form : ∀ i, Matrix.PosDef (G i)} {sSq : Γ.ι → ℚ} {sStar : Γ.ι → ℝ}
    (F : Scheme.Fast Γ fun i => classScheme (form i) (W i) (sSq i) (sStar i) (ν i) (k i + 1))
    (hG : Poly Γ G) (modulus : Poly Γ fun i => levelForm (G i) (k i + 1)) {x : ∀ i, Gamma (G i) (k i)} (hx : Poly Γ x)
    {l : ∀ i, (ok_classScheme (form i) (W i) (sSq i) (sStar i) (ν i) (k i + 1)).Store} (hl : Poly Γ l) :
    Poly Γ fun i => toAut (G i) (k i) (x i) • l i := by
  have matrix := gamma_matrix F.rank hG hx
  have moved := (modulus.weaken.reduceByRows ((const 1).mulVec matrix.weaken var)).congr
    (a' := fun p : (Γ.all fun i => Fin (r i) → ℤ).ι => (toAut _ _ (x p.1) (Submodule.Quotient.mk p.2.1)).rep)
    fun p => classRep_mulVec (form p.1) (x p.1) p.2.1
  let next i (c : Fin (r i) → ℤ) := (toAut _ _ (x i) (Submodule.Quotient.mk c)).rep
  have code : Poly (Γ.all fun i => Fin (r i) → ℤ) fun p => next p.1 p.2.1 :=
    moved.resize_small (Small.pi (.fin F.rank) F.small).weaken fun _ _ => ⟨_, _, rfl⟩
  have codes : Poly (Γ.all fun i => Fin (r i) → Fin (r i) → ℤ) fun p => next p.1 ∘ p.2.1 :=
    var.fun_map (code.feed (f := next) Ctx.Le.refl.ext⁺ var fun _ => trivial)
  have reduced : Poly (Γ.all fun i => Fin (r i) → Fin (r i) → ℤ) fun p j => classRep (G p.1) (k p.1 + 1) (p.2.1 j) :=
    var.fun_map (modulus.weaken.weaken.reduceByRows var)
  exact Scheme.Fast.store_move (move := fun i c => toAut _ _ (x i) (Submodule.Quotient.mk c))
    (red := fun i => classRep (G i) (k i + 1)) reduced (fun i => classRep_rep (form i)) codes
    (fun i a => congrArg _ (Cls.mk_rep (form i) a)) hl

/-! ## The circuits -/

private theorem QStg.only {Q : QCtx} {K A B : Q.all.ι → Type} [∀ j, Enc (K j)] [∀ j, Enc.Injective (K j)]
    [∀ j, Enc (A j)] [∀ j, Enc (B j)] [Extra] {rev : Prop} {a : ∀ j, K j} {C : ∀ j, Staged (A j) (B j)} (hQ : Q.Ok)
    (ha : Poly Q.all a) (h : ∀ {P}, let Q' := Q.ext (fun j => {x // x = a j}) P
      Q'.Ok → Poly Q'.all (fun p => a p.1) → QStg Q' rev ⊤ ⊤ fun p => C p.1) :
    QStg Q rev ⊤ ⊤ fun j => only (a j) (C j) :=
  have hv : Poly Q.all fun j => (⟨a j, rfl⟩ : {x // x = a j}) := ha.of_enc fun _ => rfl
  .given_share hQ hv fun held => h (hQ.ext hv.small) (held.of_enc fun _ => rfl)

section
variable {Q : QCtx} {r k d w : Q.par.ι → ℕ} {R : Q.par.ι → ℚ}
  {G W : ∀ j, Matrix (Fin (r (Q.π j))) (Fin (r (Q.π j))) ℤ} {form : ∀ j, Matrix.PosDef (G j)}
  {A : Q.all.ι → Type} [∀ j, Enc (A j)] (hr : PolyU Q.par r) (hk : PolyU Q.par k) (hd : PolyU Q.par d)
  (hR : Poly Q.par R) (hG : Poly Q.all G) (hW : Poly Q.all W) (short : ∀ j, IsShortDual (G j) (W j) (R (Q.π j)))
  [Extra] (hQ : Q.Ok) {rev : Prop}
include hr hk hd hR hG hW short hQ

/-- The action on the strings, the Hermite normal form of `2^κ G` being held; `G⁻¹` and `(v_i)` only bound the size of
the register. -/
private theorem QStg.moving {x : ∀ j, Gamma (G j) (k (Q.π j))} (hx : Poly Q.all x)
    (modulus : Poly Q.all fun j => levelForm (G j) (k (Q.π j) + 1)) : QStg Q rev ⊤ ⊤ fun j => .writes
      (fun l : (ok_scheme (form j) (W j) (R (Q.π j)) (d (Q.π j)) (k (Q.π j) + 1)).Store => toAut _ _ (x j) • l) id :=
  have rank := PolyEnum.fin (hQ.poly hr)
  have inverse := Poly.ratInv (hQ.poly hr) hG
  have basis := (Low.shortBasis (hQ.poly hr) hG form (hQ.poly hR) short).resize (.const 1) rank rank
    (inverse.basisOfFullRank hW (fun j => (form j).map_intCast.inv) (fun j => (short j).det_ne) rank)
  have F := fast_scheme (hQ.poly hr) hG form (hQ.poly hk.un_succ) inverse (hQ.poly hR) short basis modulus (hQ.poly hd)
  F.stg_move (ν := fun i => 4 * r i * d i) hQ
    (.toAut_smul F.weaken hG.weaken modulus.weaken hx.weaken .var)
    ((Poly.toAut_smul F.weaken hG.weaken modulus.weaken
      (Poly.gamma_inv (hQ.poly hk) (.formMod (hQ.poly hk) hG) hx).weaken .var).congr fun _ => by rw [map_inv])

/-- The action of `Γ` on the register of `Prep`, in stages. -/
theorem QStg.prepAction [∀ j, Enc.Injective (A j)]
    (reg : Q.Reg fun j => Samples (4 * r (Q.π j) * d (Q.π j)) (r (Q.π j)) (w (Q.π j)) (A j)) :
    QStg (Q.reg fun j => Gamma (G j) (k (Q.π j))) rev ⊤ ⊤ fun p =>
      finiteAction (form p.1) (W p.1) (R (Q.π p.1)) (d (Q.π p.1)) (k (Q.π p.1)) (w (Q.π p.1)) (A p.1) p.2.1 := by
  have ok := hQ.ext (Small.gamma (G := G) (hQ.pbd hr.bd) (hQ.pbd hk.bd))
  have modulus := Poly.modulus (ok.poly hr) hG.weaken (form ·.1) (ok.poly hk.un_succ)
  refine (tidy (QStg.only (Q := Q.reg _) ok modulus fun ok M => ?_)).before_all reg.weaken
  exact moving (Q := (Q.reg _).ext _ _) hr hk hd hR hG.weaken⁺ hW.weaken⁺ (short ·.1.1) ok Poly.var.weaken M

end

variable {Q : QCtx} (hQ : Q.Ok) {r β d k : Q.par.ι → ℕ} {R ε : Q.par.ι → ℚ} (hr : PolyU Q.par r) (hβ : PolyU Q.par β)
  (hd : PolyU Q.par d) (hR : Poly Q.par R) (hε : Poly Q.par ε)
  {G W : ∀ j, Matrix (Fin (r (Q.π j))) (Fin (r (Q.π j))) ℤ} (hG : Poly Q.all G) (hW : Poly Q.all W)
  (h : ∀ j, PrepInput (β (Q.π j)) (R (Q.π j)) (d (Q.π j)) (ε (Q.π j)) (G j) (W j))

include hr hd hε in
private theorem Poly.columnError : Poly Q.par fun i => ε i / (4 * r i * d i) :=
  Brief.resize (by poly [hr.bd, hd.bd]) (by poly)

include hd in
private theorem PBd.ceil_d : PBd Q.par fun i => ⌈(d i : ℚ)⌉₊ := hd.bd.of_le fun _ => (Nat.ceil_natCast _).le

include hβ hd in
private theorem PolyU.kleinBits : PolyU Q.par fun i => kleinBits (dataBits (β i) (d i)) := by
  have bits : PolyU Q.par fun i => dataBits (β i) (d i) :=
    .resize_un (by poly [dataBits]) (by poly [dataBits, hβ.bd, hd.bd])
  exact bits.un_mul (bits.un_add (.const (UnaryNumber.mk 4)))

include hr hβ hd hε in
theorem PolyU.columnWidth : PolyU Q.par fun i => columnWidth (r i) (β i) (d i) (ε i) :=
  (PolyU.kleinReg hr hd.toPoly.rat_natCast (.ceil_d hd) (.columnError hr hd hε) (.kleinBits hβ hd)).un_max
    (.resize_un (by poly [coordWidth]) (by poly [coordWidth, hβ.bd, hd.bd]))

include hr hβ hd hε in
/-- The empty registers of one sample. -/
theorem Poly.columnZero : Poly Q.par fun i =>
    (0 : (Fin (r i) → ZMod (2 ^ columnWidth (r i) (β i) (d i) (ε i))) × ColumnAnc (r i) (β i) (d i) (ε i)) :=
  (Poly.pi_zero (.fin hr) ((Poly.const 2).nat_pow (.columnWidth hr hβ hd hε)).zmod_zero).mk
    (.kleinAnc_zero hr hd.toPoly.rat_natCast (.ceil_d hd) (.columnError hr hd hε) (.kleinBits hβ hd))

include hQ hr hβ hd hR hε hG hW h

/-- The stages after `G⁻¹`, the basis `(v_i)`, its Gram matrix, the Hermite normal form of `2^κ G` and `W⁻¹` have been
computed. -/
private theorem QStg.afterGram [Extra] [Extra.Had] (hk : PolyU Q.par k) (inverse : Poly Q.all fun j => (ratM (G j))⁻¹)
    (basis : Poly Q.all fun j => basisOfFullRank (ratM (G j))⁻¹ (W j))
    (gram : Poly Q.all fun j => rowsGram (ratM (G j))⁻¹ (basisOfFullRank (ratM (G j))⁻¹ (W j)))
    (modulus : Poly Q.all fun j => levelForm (G j) (k (Q.π j) + 1)) (hD : Poly Q.all fun j => (ratM (W j))⁻¹) :
    QStg Q False ⊤ ⊤ fun j =>
      (h j).afterGram (k (Q.π j)) (rowsGram (ratM (G j))⁻¹ (basisOfFullRank (ratM (G j))⁻¹ (W j))) := by
  have form j := (h j).form
  have short j := (h j).short
  have ha := hd.toPoly.rat_natCast
  have hw := PolyU.columnWidth hr hβ hd hε
  have superposition := lem_superposition.staged (rev := False) hQ hr ha (.ceil_d hd) (.columnError hr hd hε)
    (.kleinBits hβ hd) hw gram (hQ.poly (ha.rat_mul hR)) fun j => (h j).kleinData_rows
  have zero := Poly.columnZero hr hβ hd hε
  have F := fast_scheme (hQ.poly hr) hG form (hQ.poly hk.un_succ) inverse (hQ.poly hR) short basis modulus (hQ.poly hd)
  let Y j := Samples (4 * r (Q.π j) * d (Q.π j)) (r (Q.π j))
    (columnWidth (r (Q.π j)) (β (Q.π j)) (d (Q.π j)) (ε (Q.π j)))
    (ColumnAnc (r (Q.π j)) (β (Q.π j)) (d (Q.π j)) (ε (Q.π j)))
  let K j := PrepInput.Parts (G j) (W j) (R (Q.π j)) (d (Q.π j))
  have parts : Poly (Q.on Y) fun p => (⟨_, p.2.1.coords, rfl⟩ : K p.1) :=
    (Poly.parts (Γ := Q.on Y) (fun p => h p.1) F.weaken basis.weaken .var).of_enc fun _ => rfl
  have value : Poly (Q.on K) fun p => (h p.1).ofParts (k (Q.π p.1) + 1) p.2.1 :=
    .ofParts (Γ := Q.on K) (fun p => h p.1) F.weaken .var
  exact F.stg_classStagesVia (ν := fun i => 4 * r i * d i) (h := fun j => ok_scheme (form j) (W j) _ _ _)
    (.resize_un (by poly) (by poly [hr.bd, hd.bd])) hw
    (superposition.onZero (hQ.poly zero)) (K := K) (v := fun j z => ⟨_, z, rfl⟩) (out := fun j => (h j).ofParts _)
    parts value
    (.ofStore (hQ.poly hr) hG form (hQ.poly hk.un_succ) inverse hW (hQ.poly hR) short basis modulus hD
      (hQ.poly hd))

private theorem QStg.afterBasis [Extra] [Extra.Had] (hk : PolyU Q.par k) (inverse : Poly Q.all fun j => (ratM (G j))⁻¹)
    (basis : Poly Q.all fun j => basisOfFullRank (ratM (G j))⁻¹ (W j)) :
    QStg Q False ⊤ ⊤ fun j => (h j).afterBasis (k (Q.π j)) := by
  have rank := PolyEnum.fin (hQ.poly hr)
  obtain ⟨_, hm, inv⟩ := Low.ratInv hG
  obtain ⟨_, hb, short⟩ := Low.shortBasis (hQ.poly hr) hG (h · |>.form) (hQ.poly hR) (h · |>.short)
  have gram := Poly.resize_ht (.const 1) rank rank
    ((((hb.add hm).add (hQ.pbd hr.bd)).add hb).add (hQ.pbd hr.bd))
    (fun j => (inv j).rowsGram (ht_int.1 (short j))) (inverse.rowsGram basis rank rank)
  have ok := hQ.ext gram.small
  refine .given_share hQ gram fun H => ?_
  refine .only ok (.modulus (ok.poly hr) hG.weaken (h ·.1 |>.form) (ok.poly hk.un_succ)) fun ok M => ?_
  refine .only ok (Poly.ratInv (hQ.poly hr) hW).weaken⁺ fun ok D => ?_
  exact afterGram ok hr hβ hd hR hε hG.weaken⁺ hW.weaken⁺ (h ·.1.1.1) hk inverse.weaken⁺ basis.weaken⁺ H.weaken⁺
    M.weaken D

private theorem QStg.afterInverse [Extra] [Extra.Had] (hk : PolyU Q.par k)
    (inverse : Poly Q.all fun j => (ratM (G j))⁻¹) : QStg Q False ⊤ ⊤ fun j => (h j).afterInverse (k (Q.π j)) := by
  have pos j := (h j).form.map_intCast.inv
  have full j := (h j).short.det_ne
  unfold PrepInput.afterInverse
  have rank := PolyEnum.fin (hQ.poly hr)
  have size := hW.leafCount
  refine .only hQ (hW.flagBasis full rank) fun ok F => ?_
  refine .only ok (inverse.weaken.reducing F (fun _ => rfl) (pos ·.1) (full ·.1) size.weaken rank.weaken).coefficients
    fun ok μ => ?_
  refine .only ok ((inverse.weaken.weaken.reducing F.weaken (fun _ => rfl) (pos ·.1.1) (full ·.1.1) size.weaken⁺
    rank.weaken.weaken).rows μ) fun ok N => ?_
  have low := Low.shortBasis (hQ.poly hr) hG (h · |>.form) (hQ.poly hR) (h · |>.short)
  refine .only ok (Low.resize low.weaken.weaken.weaken (.const 1) rank.weaken⁺ rank.weaken⁺
    ((inverse.weaken.weaken.weaken.reducing F.weaken⁺ (fun _ => rfl) (pos ·.1.1.1) (full ·.1.1.1)
      size.weaken⁺ rank.weaken.weaken.weaken).result N)) fun ok V => ?_
  exact afterBasis ok hr hβ hd hR hε hG.weaken⁺ hW.weaken⁺ (h ·.1.1.1.1) hk inverse.weaken⁺ V

/-- Proposition 3.8, for `κ = k + 1`: the circuit is constructed from `r`, `β`, `R`, `d`, `κ`, `ε` and takes `G` and
`(χ_i)` as input. -/
theorem QStg.prep [Extra] [Extra.Had] (hk : PolyU Q.par k) : QStg Q False ⊤ ⊤ fun j => (h j).circuit (k (Q.π j)) :=
  .only hQ (Poly.ratInv (hQ.poly hr) hG) fun ok inverse =>
    afterInverse ok hr hβ hd hR hε hG.weaken hW.weaken (h ·.1) hk inverse

end QL
