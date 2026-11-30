/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Three.Pseudo
public import QL.Text.Alg.Course.Meets
public import QL.Run.Short.Lists
import QL.Run.Inside.Det
import QL.Poly.Tactic.Reuse.Keep
public import QL.P01.Data.Input.Pseudo
import QL.P01.Data.Input.Entries
public import QL.P01.Data.Poly.Mod

/-! # Pseudo-bases of saturated submodules in polynomial time (Lemma C.3 (a))

First the single objects, then the texts that compute them one from another. -/

public section

namespace QL

open NumberField Matrix Module

section Objects
variable {Γ : Ctx} {k : Γ.ι → ℕ} {ι : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)]
  [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] {S : ∀ i, Submodule (EN (k i)) (ι i → EN (k i))}
  {W : ∀ i, Submodule (ON (k i)) (ι i → EN (k i))} [∀ i, IsFG (W i)] {j : ∀ i, ι i}
  {G : ∀ i, Matrix (ι i) (ι i) (EN (k i))} (hk : PolyU Γ fun i => 2 ^ k i) (hι : PolyEnum Γ ι)

/-! ## Heights -/

/-- Generators of `G_n`: the rows of the projector onto `S` and the first `n` unit vectors. -/
private noncomputable def pbRows {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι]
    (S : Submodule (EN k) (ι → EN k)) (n : ℕ) : ι ⊕ ι → ι → EN k :=
  Sum.elim (projOf S).row fun j => if Enumeration.pos j < n then Pi.single j 1 else 0

private theorem span_pbRows {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι]
    (S : Submodule (EN k) (ι → EN k)) (n : ℕ) : Submodule.span (EN k) (Set.range (pbRows S n)) = pbSpace S n := by
  rw [pbRows, Set.Sum.elim_range, Submodule.span_union, span_projOf, pbSpace]
  refine congrArg _ (le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ?_)) (Submodule.span_mono ?_))
  · split
    exacts [Submodule.subset_span ⟨j, ‹_›, rfl⟩, zero_mem _]
  · rintro _ ⟨j, hj, rfl⟩
    exact ⟨j, ite_eq_left hj⟩

private theorem ht_pbRows {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι]
    (S : Submodule (EN k) (ι → EN k)) (n : ℕ) : Ht (leafCount S) (of (pbRows S n)) := by
  obtain ⟨d, pos, le, tame⟩ := ht_iff.1 (Ht.of_leafCount (projOf S))
  refine ht_iff.2 ⟨d, pos, le, fun j a => ?_⟩
  cases j with
  | inl j => exact tame j a
  | inr j =>
    refine (tame j a).of_or (by positivity) (.inr ?_)
    simp only [pbRows, of_apply, Sum.elim_inr, ite_apply, Pi.single_apply, Pi.zero_apply]
    split_ifs <;> simp

section Heights
variable (hS : PBd Γ fun i => leafCount (S i))
include hk hι hS

omit [∀ i, Enc.Injective (ι i)] in
private theorem exists_ht_pbSpace : ∃ q, PBd Γ q ∧ ∀ i n, Ht (q i) (1 - projOf (pbSpace (S i) n)) := by
  have hc := hι.card_bd
  exact ⟨_, by poly, fun i n => span_pbRows (S i) n ▸ (ht_pbRows (S i) n).one_sub_projOf_span⟩

omit [∀ i, Enc.Injective (ι i)] in
private theorem exists_ht_pbFun : ∃ p, PBd Γ p ∧ ∀ i j, HtOn (p i) fun y => ∃ a, y = pbFun (S i) j a := by
  obtain ⟨q, hq, space⟩ := exists_ht_pbSpace hk hι hS
  have inverse i j := (HtOn.mono (S' := (· = (1 - projOf (pbSpace (S i) (Enumeration.pos j))) j j)) (space i _)
    fun _ e => ⟨j, j, e⟩).en_inv
  exact ⟨_, by poly, fun i j => ((inverse i j).mul (space i _)).mono fun _ ⟨a, e⟩ => ⟨_, _, rfl, ⟨j, a, rfl⟩, e⟩⟩

variable (hW : PBd Γ fun i => leafCount (W i)) (j)
include hW

private theorem exists_ht_pbBasis : ∃ n, PBd Γ n ∧ ∀ i, CoordHt (n i) (Set.range (pbBasis (S i) (W i) (j i))) :=
  have ⟨_, hq, space⟩ := exists_ht_pbSpace hk hι hS
  exists_coordHt_inf hk hι (fun i => space i _) hW hq

/-- The height of the generators `π_j(w_l)` of `𝔟_j`. -/
private theorem exists_ht_values : ∃ v, PBd Γ v ∧
    ∀ i, HtOn (v i) (· ∈ Set.range (pbValues (S i) (W i) (j i))) := by
  obtain ⟨p, hp, functional⟩ := exists_ht_pbFun hk hι hS
  obtain ⟨n, hn, basis⟩ := exists_ht_pbBasis j hk hι hS hW
  have hc := hι.card_bd
  refine ⟨_, by poly, fun i => ((basis i).htOn_vec.dot (functional i (j i)) Nat.lt_two_pow_self.le).mono ?_⟩
  exact Set.forall_mem_range.2 fun l => ⟨_, _, fun a => ⟨_, ⟨l, rfl⟩, a, rfl⟩, fun a => ⟨a, rfl⟩, rfl⟩

omit hk hι hS hW [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] in
private theorem span_pbValues (i) :
    Submodule.span ℤ (Set.range (pbValues (S i) (W i) (j i))) = NumberFields.grp (pbIdeal (S i) (W i) (j i)) :=
  Submodule.ext fun b => by
    change b ∈ Submodule.span ℤ (Set.range fun l => pbBasis (S i) (W i) (j i) l ⬝ᵥ pbFun (S i) (j i)) ↔ _
    simp only [Submodule.mem_span_range_iff_exists_fun, dotProduct_comm _ (pbFun (S i) (j i))]
    exact (mem_pbIdeal_iff_sum IsFG.fg).symm

private theorem exists_near_pbIdeal : ∃ b, PBd Γ b ∧ ∀ i, NumberFields.Near (b i) (pbIdeal (S i) (W i) (j i)) := by
  obtain ⟨v, hv, values⟩ := exists_ht_values j hk hι hS hW
  have near i :=
    NumberFields.Near.of_span (I := pbIdeal (S i) (W i) (j i)) (values i) (span_eq_of_span_int (span_pbValues j i))
  exact ⟨_, by poly, near⟩

end Heights

section Solve
variable {𝔞 : ∀ i, FractionalIdealOf (EN (k i))} {v : ∀ i, ι i → EN (k i)} {b m : Γ.ι → ℕ}
  (near : ∀ i, NumberFields.PiNear (b i) fun _ : ι i => 𝔞 i) (ht : ∀ i, HtOn (m i) (· ∈ Set.range (v i)))
include near ht
omit [∀ i, DecidableEq (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)]

/-- The height of the system `∑ c_l v_l = 1` for `c_l ∈ 𝔞`. -/
private theorem coordHt_system (i) : CoordHt (0 + (m i + (2 ^ k i + b i) + Fintype.card (ι i)) + 1)
    (Set.range (Fin.cons (-1) fun l => v i ⬝ᵥ zb (directSumOfIdeals fun _ : ι i => 𝔞 i) l : Fin (_ + 1) →
      EN (k i))) := by
  have minus_one : HtOn 0 (· = (-1 : EN (k i))) := .of_tame Tame.one.neg one_pos le_rfl le_rfl
  refine (minus_one.union ((ht i).dot (near i).coordHt.htOn_vec Nat.lt_two_pow_self.le)).coordHt
    (Set.forall_mem_range.2 (Fin.cases (.inl rfl) fun l => .inr ?_))
  exact ⟨_, _, fun a => ⟨a, rfl⟩, fun a => ⟨_, ⟨l, rfl⟩, a, rfl⟩, rfl⟩

/-- The height of its solution. -/
private theorem exists_ht_solve (hk : PBd Γ fun i => 2 ^ k i) (hι : PBd Γ fun i => Enumeration.card (ι i))
    (hb : PBd Γ b) (hm : PBd Γ m) : ∃ c, PBd Γ c ∧ ∀ i, HtOn (c i) fun y => ∃ a, y = zSolve
      ((directSumOfIdeals fun _ : ι i => 𝔞 i).restrictScalars ℤ)
      ((dotProductBilin (EN (k i)) (EN (k i)) (v i)).restrictScalars ℤ) 1 a := by
  have hl : PBd Γ fun i => zrk (directSumOfIdeals fun _ : ι i => 𝔞 i) := (hι.mul hk).of_le fun _ => finrank_le_qdim _
  have hc : PBd Γ fun i => Fintype.card (ι i) := hι.of_le fun i => (Enumeration.card_eq _).ge
  refine ⟨_, ?_, fun i => (near i).coordHt.combinations.htOn_vec.mono fun _ ⟨a, e⟩ =>
    ⟨_, ⟨_, (coordHt_system near ht i).abs_intSolve_le, rfl⟩, a, e⟩⟩
  poly

end Solve

namespace Poly

include hk hι

omit hk [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] in
private theorem pos (hj : Poly Γ j) : Poly Γ fun i => Enumeration.pos (j i) := (enumEquiv_symm hι hj).fin_val

/-- The linear system over `ℤ` for `c_l ∈ 𝔞` with `∑ c_l v_l = 1`. -/
private theorem solveInIdeal {𝔞 : ∀ i, FractionalIdealOf (EN (k i))} {v : ∀ i, ι i → EN (k i)} {b m : Γ.ι → ℕ}
    (hc : PBd Γ fun i => Enumeration.card (ι i)) (h : Poly Γ 𝔞) (hv : Poly Γ v) (hb : PBd Γ b) (hm : PBd Γ m)
    (near : ∀ i, NumberFields.PiNear (b i) fun _ : ι i => 𝔞 i) (ht : ∀ i, HtOn (m i) (· ∈ Set.range (v i))) :
    Poly Γ fun i => QL.zSolve ((QL.directSumOfIdeals fun _ => 𝔞 i).restrictScalars ℤ)
      ((dotProductBilin (EN (k i)) (EN (k i)) (v i)).restrictScalars ℤ) 1 := by
  have ideals : Poly Γ fun i => QL.directSumOfIdeals fun _ : ι i => 𝔞 i :=
    idealPi_of_near hk hι hc (lam hι h.weaken) hb near
  refine ideals.share ?_
  keep ideals
  have dim : PBd Γ fun i => QCoord.dim (ι i → EN (k i)) := hc.mul hk.bd
  have rank := un_zrank ideals.restrictScalars_int
  have basis := zBasis ideals.restrictScalars_int
  have images : Poly Γ fun i l => v i ⬝ᵥ QL.zb (QL.directSumOfIdeals fun _ : ι i => 𝔞 i) l :=
    lam (.fin rank) (dotProduct (.en_one hk.weaken) hv.weaken (basis.weaken.app var))
  obtain ⟨c, digits, height⟩ := exists_ht_solve near ht hk.bd hc hb hm
  have card : PBd Γ fun i => Fintype.card (ι i) := hc.of_le fun i => (Enumeration.card_eq _).ge
  have count : PBd Γ fun i => zrk (QL.directSumOfIdeals fun _ : ι i => 𝔞 i) := dim.of_le fun _ => finrank_le_qdim _
  have system := coordHt_system near ht
  have short := images.resize_small (.finPi count (.coords (en_one hk).ring_zero hk.bd (by poly) (by poly)))
    fun i l j => ⟨(system i).den_le _ ⟨l.succ, rfl⟩ j, (system i).abs_le _ ⟨l.succ, rfl⟩ j⟩
  have integers := intSolve_of_ht (en_one hk).ring_zero hk.bd (rank.resize count.leafCount_un) short
    (en_one hk).ring_neg (by poly) system (.fin hk)
  exact resize_htVec (en_one hk) hι digits height (latPoint_fin (vec_zero hk hι) basis integers)

private theorem _root_.QL.exists_ht_pbVec_of_ne (hS : PBd Γ fun i => QL.leafCount (S i))
    (hW : PBd Γ fun i => QL.leafCount (W i)) (ne : ∀ i, QL.pbIdeal (S i) (W i) (j i) ≠ 0) :
    ∃ f, PBd Γ f ∧ ∀ i, HtOn (f i) fun y => ∃ a, y = QL.pbVec (S i) (W i) (j i) a := by
  obtain ⟨n, hn, basis⟩ := exists_ht_pbBasis j hk hι hS hW
  obtain ⟨v, hv, values⟩ := exists_ht_values j hk hι hS hW
  obtain ⟨b, hb, near⟩ := exists_near_pbIdeal j hk hι hS hW
  have hr : PBd Γ fun i => zrk (QL.pbStage (S i) (W i) (Enumeration.pos (j i) + 1)) := .zrk hk hι
  obtain ⟨c, hc, coef⟩ := exists_ht_solve (fun i => (near i).inv.pi (inv_ne_zero (ne i))) values hk.bd
    (hr.of_le fun _ => (Enumeration.card_fin _).le) hb hv
  refine ⟨_, (hc.add (hk.bd.add hn)).add hr, fun i =>
    ((coef i).dot (basis i).htOn_vec ((Fintype.card_fin _).trans_le Nat.lt_two_pow_self.le)).mono ?_⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨_, fun l => pbBasis _ _ _ l a, fun l => ⟨l, rfl⟩, fun l => ⟨_, ⟨l, rfl⟩, a, rfl⟩, rfl⟩

/-- The height of `f_j = ∑ c_l w_l`. -/
private theorem _root_.QL.exists_ht_pbVec (hS : PBd Γ fun i => QL.leafCount (S i))
    (hW : PBd Γ fun i => QL.leafCount (W i)) :
    ∃ f, PBd Γ f ∧ ∀ i, HtOn (f i) fun y => ∃ a, y = QL.pbVec (S i) (W i) (j i) a := by
  obtain ⟨f, hf, height⟩ := exists_ht_pbVec_of_ne (Γ := Γ.sub fun i => QL.pbIdeal (S i) (W i) (j i) ≠ 0)
    (j := fun p => j p.1) hk.weakenSub hι.weakenSub hS.weakenSub hW.weakenSub fun p => p.2
  refine ⟨_, hf.of_sub, fun i => ?_⟩
  split_ifs with ne
  · exact height ⟨i, ne⟩
  · exact (HtOn.of_tame Tame.zero one_pos le_rfl zero_le_one).mono fun _ ⟨a, e⟩ => by
      rw [e, pbVec_eq_zero (not_not.1 ne), Pi.zero_apply]

section
variable (hS : Poly Γ S)
include hS

private theorem pbSpace {n : Γ.ι → ℕ} (hn : Poly Γ n) : Poly Γ fun i => pbSpace (S i) (n i) := by
  have h1 := en_one hk
  have units : Poly Γ fun i j => if Enumeration.pos j < n i then (Pi.single j 1 : ι i → EN (k i)) else 0 :=
    lam hι (ite' ((pos hι.weaken var).nat_lt hn.weaken) (pi_single hι.weaken var h1.weaken h1.ring_zero.weaken)
      (vec_zero hk hι).weaken)
  exact (span_rows hk hι (hι.sum hι) (hS.projOf.rows.fun_sum_elim units) hS.leafCount
    fun i => ht_pbRows (S i) (n i)).congr fun i => span_pbRows ..

/-- Lemma C.3 (a): the spaces `G_0, …, G_r`. -/
private theorem pbSpaces : Poly Γ fun i (n : Fin (Enumeration.card (ι i) + 1)) => QL.pbSpace (S i) n :=
  hS.share fun hS => lam (.fin hι.enumCard.un_succ.weaken) (pbSpace hk.weaken⁺ hι.weaken⁺ hS.weaken var.fin_val)

private theorem pbFun_of (spaces : Poly Γ fun i (n : Fin (Enumeration.card (ι i) + 1)) => QL.pbSpace (S i) n)
    (hj : Poly Γ j) : Poly Γ fun i => pbFun (S i) (j i) := by
  have space : Poly Γ fun i => QL.pbSpace (S i) (Enumeration.pos (j i)) :=
    ((spaces.app (enumEquiv_symm hι hj).fin_castSucc).congr fun _ => congrArg _ (Fin.val_castSucc _)).resize
      (pbSpace hk hι hS (pos hι hj)).leafCount
  have row := ((matrix_one (en_one hk) hι).matrix_sub space.projOf).matrix_app hj
  obtain ⟨_, hp, height⟩ := exists_ht_pbFun hk hι hS.leafCount
  exact resize_htVec (en_one hk) hι hp (fun i => height i (j i)) <| row.share fun row =>
    smul_vec (field_inv (row.app hj.weaken)) row

/-- The components orthogonal to `S` of the members of a family. -/
theorem orthPart {κ : Γ.ι → Type} [∀ i, Enumeration (κ i)] [∀ i, Enc (κ i)] [∀ i, Enc.Injective (κ i)]
    {x : ∀ i, κ i → ι i → EN (k i)} (hG : Poly Γ G) (hx : Poly Γ x) :
    Poly Γ fun i j => orthPart (S i) (G i) (x i j) := by
  have paired := matrix_mul (.en_one hk) hι hS.projOf hG
  have one := en_one hk
  have normal := (matrix_mul one hι paired hS.projOf).matrix_add ((matrix_one one hι).matrix_sub hS.projOf)
  have along := (matrix_mul one hι (matrix_mul one hι hS.projOf (matrix_inv normal)) paired).congr
    fun _ => (Matrix.mul_assoc ..).symm
  exact lam hx.enum_of_fun (pi_sub (hx.weaken.app var) (mulVec (.en_one hk.weaken) along.weaken
    (hx.weaken.app var)) (ring_sub var.fst var.snd))

variable (hW : Poly Γ W)
include hW

private theorem pbStage_of (spaces : Poly Γ fun i (n : Fin (Enumeration.card (ι i) + 1)) => QL.pbSpace (S i) n)
    (hj : Poly Γ j) : Poly Γ fun i => pbStage (S i) (W i) (Enumeration.pos (j i) + 1) :=
  have ⟨_, hq, height⟩ := exists_ht_pbSpace hk hι hS.leafCount
  have space : Poly Γ fun i => QL.pbSpace (S i) (Enumeration.pos (j i) + 1) :=
    ((spaces.app (enumEquiv_symm hι hj).fin_succ).congr fun _ => congrArg _ (Fin.val_succ _)).resize
      (pbSpace hk hι hS (pos hι hj).nat_succ).leafCount
  mod_inf_of_ht hk hι (fun i => height i _) hW space hq

/-- Lemma C.3 (a): the values `π_j(w_l)` from `W_j` and `π_j`. -/
theorem pbValues_of (stage : Poly Γ fun i => QL.pbStage (S i) (W i) (Enumeration.pos (j i) + 1))
    (form : Poly Γ fun i => QL.pbFun (S i) (j i)) : Poly Γ fun i => pbValues (S i) (W i) (j i) :=
  have hl := enum_zrk hk hι stage
  have basis : Poly Γ fun i => of (pbBasis (S i) (W i) (j i)) := zb stage
  have ⟨_, hv, height⟩ := exists_ht_values j hk hι hS.leafCount hW.leafCount
  resize_htVec (en_one hk) hl hv (fun i => (height i).mono fun _ ⟨l, e⟩ => ⟨l, e.symm⟩)
    (mulVec (.en_one hk) basis form hl)

/-- Lemma C.3 (a): the ideal `𝔟_j` from the `π_j(w_l)`. -/
theorem pbIdeal_of (values : Poly Γ fun i => QL.pbValues (S i) (W i) (j i)) :
    Poly Γ fun i => pbIdeal (S i) (W i) (j i) :=
  have ⟨_, hv, height⟩ := exists_ht_values j hk hι hS.leafCount hW.leafCount
  have ⟨_, hb, near⟩ := exists_near_pbIdeal j hk hι hS.leafCount hW.leafCount
  (ideal_of_grp ((en_one hk).ring_zero.zspan_range values) (span_pbValues j)).resize_small (.idealNear hk hb) near

section
variable (stage : Poly Γ fun i => QL.pbStage (S i) (W i) (Enumeration.pos (j i) + 1))
  (ideal : Poly Γ fun i => QL.pbIdeal (S i) (W i) (j i))
include stage ideal

private theorem pbCoef_of_ne (dual : Poly Γ fun i => FractionalIdeal.dual ℤ ℚ (1 : FractionalIdealOf (EN (k i))))
    (values : Poly Γ fun i => QL.pbValues (S i) (W i) (j i))
    (ne : ∀ i, QL.pbIdeal (S i) (W i) (j i) ≠ 0) : Poly Γ fun i => pbCoef (S i) (W i) (j i) := by
  obtain ⟨v, hv, height⟩ := exists_ht_values j hk hι hS.leafCount hW.leafCount
  obtain ⟨b, hb, near⟩ := exists_near_pbIdeal j hk hι hS.leafCount hW.leafCount
  have inverse := (Poly.ideal_inv_of hk dual ideal).resize_small (.idealNear hk hb) fun i
    => (near i).inv
  exact solveInIdeal hk (enum_zrk hk hι stage) ((PBd.zrk hk hι).of_le fun _ => (Enumeration.card_fin _).le) inverse
    values hb hv
    (fun i => (near i).inv.pi (inv_ne_zero (ne i))) height

/-- Lemma C.3 (a): the coefficients `c_l` from `𝔟_j` and the `π_j(w_l)`; they are zero if `𝔟_j = 0`. -/
theorem pbCoef_of (dual : Poly Γ fun i => FractionalIdeal.dual ℤ ℚ (1 : FractionalIdealOf (EN (k i))))
    (values : Poly Γ fun i => QL.pbValues (S i) (W i) (j i)) : Poly Γ fun i => pbCoef (S i) (W i) (j i) := by
  classical
  have solved := pbCoef_of_ne (Γ := Γ.sub fun i => ¬QL.pbIdeal (S i) (W i) (j i) = 0) hk.weakenSub hι.weakenSub
    hS.weakenSub hW.weakenSub stage.weakenSub ideal.weakenSub dual.weakenSub values.weakenSub fun p => p.2
  exact (ite (b := fun _ => 0) (NumberFields.poly_ideal_eq_zero (Poly.en_one hk) ideal)
    (vec_zero hk (enum_zrk hk hι stage)).weakenSub solved).congr
    fun i => ite_eq_right_iff.2 fun zero => (pbCoef_eq_zero zero).symm

omit ideal in
/-- Lemma C.3 (a): the vector `f_j = ∑ c_l w_l` from `W_j` and the `c_l`. -/
theorem pbVec_of (coef : Poly Γ fun i => pbCoef (S i) (W i) (j i)) : Poly Γ fun i => pbVec (S i) (W i) (j i) :=
  have basis : Poly Γ fun i => of (pbBasis (S i) (W i) (j i)) := zb stage
  have ⟨_, hf, height⟩ := exists_ht_pbVec hk hι hS.leafCount hW.leafCount
  resize_htVec (en_one hk) hι hf height (vecMul (.en_one hk) hι coef basis)

end

/-- The value of a form on two vectors of the pseudo-basis. -/
private theorem form_pbVec {j' : ∀ i, ι i} (hG : Poly Γ G) (hf : Poly Γ fun i => QL.pbVec (S i) (W i) (j i))
    (hf' : Poly Γ fun i => QL.pbVec (S i) (W i) (j' i)) :
    Poly Γ fun i => QL.pbVec (S i) (W i) (j i) ⬝ᵥ G i *ᵥ QL.pbVec (S i) (W i) (j' i) := by
  obtain ⟨_, ha, left⟩ := exists_ht_pbVec (j := j) hk hι hS.leafCount hW.leafCount
  obtain ⟨_, hb, right⟩ := exists_ht_pbVec (j := j') hk hι hS.leafCount hW.leafCount
  have card i := card_le_two_pow_leafCount (G i).row
  refine resize_htOn (en_one hk) ((ha.add ((hG.leafCount.add hb).add hG.leafCount)).add hG.leafCount) (fun i => ?_)
    (dotProduct (en_one hk) hf (mulVec (en_one hk) hG hf'))
  exact ((left i).dot (HtOn.dot (Ht.of_leafCount (G i)) (right i) (card i)) (card i)).mono fun _ e =>
    ⟨_, _, fun a => ⟨a, rfl⟩, fun a => ⟨_, _, fun b => ⟨a, b, rfl⟩, fun b => ⟨b, rfl⟩, rfl⟩, e⟩

omit hS hW [∀ i, IsFG (W i)] in
theorem enum_pbIdx (ideals : Poly Γ fun i => QL.pbIdeal (S i) (W i)) : PolyEnum Γ fun i => PbIdx (S i) (W i) :=
  .subtype hι (NumberFields.poly_ideal_eq_zero (Poly.en_one hk).weaken (ideals.weaken.app var)).not

/-- The ideals `𝔟_j ≠ 0`, taken from the list of all ideals. -/
theorem pbIdeals_of (index : PolyEnum Γ fun i => PbIdx (S i) (W i)) (ideals : Poly Γ fun i => QL.pbIdeal (S i) (W i)) :
    Poly Γ fun i (j : PbIdx (S i) (W i)) => QL.pbIdeal (S i) (W i) j :=
  have ⟨_, hb, near⟩ := exists_near_pbIdeal (Γ := Γ.all fun i => PbIdx (S i) (W i)) (fun p => p.2.1.1) hk.weaken
    hι.weaken hS.leafCount.weaken hW.leafCount.weaken
  have ideal : Poly (Γ.all fun i => PbIdx (S i) (W i)) fun p => QL.pbIdeal (S p.1) (W p.1) p.2.1.1 :=
    ideals.weaken.app var.val
  lam index (ideal.resize_small (.idealNear hk.weaken hb) near)

/-- The Gram matrix of the vectors of the pseudo-basis. -/
theorem pbGram (hG : Poly Γ G) (index : PolyEnum Γ fun i => PbIdx (S i) (W i))
    (vectors : Poly Γ fun i => QL.pbVec (S i) (W i)) :
    Poly Γ fun i => gramOn (G i).bilin fun j : PbIdx (S i) (W i) => QL.pbVec (S i) (W i) j := by
  exact matrix_ext index index ((form_pbVec hk.weaken hι.weaken hS.weaken hW.weaken hG.weaken
    (vectors.weaken.app var₁.val) (vectors.weaken.app var₂.val)).congr fun _ => rfl)

end

variable {M : ∀ i, HermitianLattice (EN (k i)) (ι i)} {e : ∀ i, (M i).metric.Over (G i)}

/-- The height of the matrix of the pseudo-basis of a lattice of full rank. -/
theorem _root_.QL.Low.pbMat [∀ i, (M i).Full] (h : PBd Γ fun i => QL.leafCount (M i).carrierModule) :
    Low Γ fun i => QL.pbMat (M i).carrierModule := by
  obtain ⟨f, hf, column⟩ := exists_ht_pbVec (Γ := Γ.all ι) (j := fun p => p.2.1) hk.weaken hι.weaken
    (sub_bot (en_one hk) hι).leafCount.weaken h.weaken
  obtain ⟨m, hm, le⟩ := hf.of_ext hι.small
  refine ⟨_, hι.card_bd.mul hm, fun i => ?_⟩
  have columns := HtOn.iUnion (m := fun _ => m i) (S := fun j y => ∃ a, y = QL.pbVec ⊥ (M i).carrierModule j a) fun j =>
    (column ⟨i, j, trivial⟩).of_le (le i j trivial)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at columns
  exact columns.ht fun a j => ⟨j, a, rfl⟩

theorem lat_data_of [∀ i, (M i).Full] (h : Poly Γ fun i => (M i).carrierModule) (hG : Poly Γ G)
    (ideals : Poly Γ fun i => QL.pbIdeal ⊥ (M i).carrierModule)
    (vectors : Poly Γ fun i => QL.pbVec ⊥ (M i).carrierModule) :
    Poly Γ fun i => (M i).data (e i) := by
  have bot := (sub_bot (en_one hk) hι).weaken (α := fun i => ι i × ι i) (P := fun _ _ => True)
  have entry := form_pbVec hk.weaken hι.weaken bot h.weaken hG.weaken (vectors.weaken.app var₁)
    (vectors.weaken.app var₂)
  exact mk ideals ((matrix_ext (A := fun i => gramOn (G i).bilin (QL.pbVec ⊥ (M i).carrierModule)) hι hι
    (entry.congr fun _ => rfl)).congr fun _ => gramQ_eq ..)

end Poly

end Objects

/-! ## The texts -/

open Alg

/-- The value of a text without calls and loops. -/
theorem Poly.of_plain {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {t : ∀ i, Alg noInterface (α i)} {a : ∀ i, α i}
    (h : Feas Γ (fun _ => ⊤) t) (plain : ∀ i, (t i).Plain (a i)) : Poly Γ a :=
  h.poly_of_silent (fun _ => id) (.const 0) (fun i => ((plain i).wp ..).trans_le zero_le)
    fun i _ out => ((plain i).out ..).1 out

section
variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {S : Interface}

theorem LatData.ofParts_eq (U : LatData (EN k) ι) : LatData.ofParts U.ideal U.T = U := dite_eq_left ⟨U.ne, U.pos⟩

theorem plain_pseudoText [Enumeration ι] [Enc ι] {κ : Type} [Enumeration κ] [Enc κ] (G₀ : Submodule (EN k) (ι → EN k))
    (W : κ → Submodule (ON k) (ι → EN k)) :
    Plain (pseudoText G₀ W : Alg S _) (fun a => pbIdeal G₀ (W a), fun a => pbVec G₀ (W a)) :=
  .step_bind <| .step_bind <| .step_bind <| .step_bind <| .step_bind <| .step_bind <| .step_bind .pure

theorem plain_dataText [Enumeration ι] [Enc ι] (M : HermitianLattice (EN k) ι) [M.Full] {G} (hG : M.metric.Over G) :
    Plain (dataText M.carrierModule G : Alg S _) (M.data hG, pbMat M.carrierModule) :=
  (plain_pseudoText ..).bind <| .step_bind <| Plain.pure.congr <|
    Prod.ext ((congrArg (LatData.ofParts _) (gramQ_eq ..)).trans (M.data hG).ofParts_eq) rfl

end

/-- Lemma C.3 (a): the pseudo-basis of `W''`; the time is `Feas.pseudoText`. -/
theorem pseudo_sub {k r : ℕ} {U : LatData (EN k) (Fin r)} {W' W : U.lat.Saturated} (le : W' ≤ W) :
    ∃ W'' : U.lat.Saturated, W'.1 ⊓ W''.1 = ⊥ ∧ W'.1 ⊔ W''.1 = W.1 ∧ (W' = ⊥ → W'' = W) ∧
      IsPseudoBasis W''.1 (fun j : PbIdx W'.span W.1 => pbIdeal W'.span W.1 j) fun j => pbVec W'.span W.1 j := by
  obtain ⟨sat, inf, sup⟩ := HermitianLattice.pbCompl_spec le
  refine ⟨⟨_, sat⟩, inf, sup, fun e => Subtype.ext ?_, isPseudoBasis_pbCompl (U.lat.fg_of_le W.2.le)⟩
  rwa [show W'.1 = ⊥ from congrArg Subtype.val e, bot_sup_eq] at sup

variable {Γ : Ctx} {k : Γ.ι → ℕ} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
  {pace : Pace} (hk : PolyU Γ fun i => 2 ^ k i)
include hk

variable {ι : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)]
  [∀ i, Enc.Injective (ι i)] (hι : PolyEnum Γ ι)
include hι

section
variable {κ : Γ.ι → Type} [∀ i, Enumeration (κ i)] [∀ i, Enc (κ i)] [∀ i, Enc.Injective (κ i)] (hκ : PolyEnum Γ κ)
  {G₀ : ∀ i, Submodule (EN (k i)) (ι i → EN (k i))} {W : ∀ i, κ i → Submodule (ON (k i)) (ι i → EN (k i))}
  [∀ i a, IsFG (W i a)] (hG₀ : Poly Γ G₀) (hW : Poly Γ W)
include hκ hG₀ hW

/-- The lines of `pseudoText` from the values `π_i(w_l)` on. -/
private theorem Feas.pseudoText_values
    (dual : Poly Γ fun i => FractionalIdeal.dual ℤ ℚ (1 : FractionalIdealOf (EN (k i))))
    (stages : Poly Γ fun i a (j : ι i) => pbStage (G₀ i) (W i a) (Enumeration.pos j + 1))
    (forms : Poly Γ fun i => pbFun (G₀ i)) :
    Feas Γ (pace := pace) ans fun i => do
      let p ← Alg.step [103, 3, 3, 0] fun a => pbValues (G₀ i) (W i a)
      let 𝔟 ← Alg.step [103, 3, 3] fun a j => idealOf (.span (ON (k i)) (Set.range (p a j)))
      let c ← Alg.step [103, 3, 4] fun a j => zSolve ((directSumOfIdeals fun _ => (𝔟 a j)⁻¹).restrictScalars ℤ)
        ((dotProductBilin (EN (k i)) (EN (k i)) (p a j)).restrictScalars ℤ) 1
      return (𝔟, ← Alg.step [103, 3, 5] fun a j => c a j ᵥ* of (pbBasis (G₀ i) (W i a) j)) := by
  have degree : PolyU ((Γ.all κ).all fun p => ι p.1) fun p => 2 ^ k p.1.1 := hk.weaken⁺
  have index : PolyEnum ((Γ.all κ).all fun p => ι p.1) fun p => ι p.1.1 := hι.weaken⁺
  have space : Poly ((Γ.all κ).all fun p => ι p.1) fun p => G₀ p.1.1 := hG₀.weaken⁺
  have module : Poly ((Γ.all κ).all fun p => ι p.1) fun p => W p.1.1 p.1.2.1 := (hW.weaken.app .var).weaken
  keep values : Poly Γ fun i a => pbValues (G₀ i) (W i a) := .lam hκ (.lam hι.weaken (.pbValues_of degree index space
    module ((stages.weaken.app .var).weaken.app .var) (forms.weaken.weaken.app .var)))
  keep ideals : Poly Γ fun i a => pbIdeal (G₀ i) (W i a) := .lam hκ (.lam hι.weaken (.pbIdeal_of degree index space
    module ((values.weaken.app .var).weaken.app .var)))
  keep coefficients : Poly Γ fun i a => pbCoef (G₀ i) (W i a) := .lam hκ (.lam hι.weaken (.pbCoef_of degree index space
    module ((stages.weaken.app .var).weaken.app .var) ((ideals.weaken.app .var).weaken.app .var) dual.weaken⁺
    ((values.weaken.app .var).weaken.app .var)))
  have vectors : Poly Γ fun i a => pbVec (G₀ i) (W i a) := .lam hκ (.lam hι.weaken (.pbVec_of degree index space
    module ((stages.weaken.app .var).weaken.app .var) ((coefficients.weaken.app .var).weaken.app .var)))
  exact (step _ vectors).bind (pure (ideals.weaken.mk .var))

/-- Lemma C.3 (a): each object is computed from the preceding ones. -/
theorem Feas.pseudoText : Feas Γ (pace := pace) ans fun i => pseudoText (G₀ i) (W i) := by
  refine share hW ?_
  keep hW
  have dual := Poly.codifferent hk
  refine share dual ?_
  keep dual
  keep spaces := Poly.pbSpaces hk hι hG₀
  keep stages : Poly Γ fun i a (j : ι i) => pbStage (G₀ i) (W i a) (Enumeration.pos j + 1) := .lam hκ (.lam hι.weaken
    (.pbStage_of hk.weaken⁺ hι.weaken⁺ hG₀.weaken⁺ (hW.weaken.app .var).weaken spaces.weaken⁺ .var))
  keep forms : Poly Γ fun i => pbFun (G₀ i) :=
    .lam hι (.pbFun_of hk.weaken hι.weaken hG₀.weaken spaces.weaken .var)
  exact pseudoText_values hk hι hκ hG₀ hW dual stages forms

end

/-- Lemma C.3 (a): the encoding of a lattice of full rank. -/
theorem Feas.dataText {M : ∀ i, HermitianLattice (EN (k i)) (ι i)} [∀ i, (M i).Full] {G}
    (over : ∀ i, (M i).metric.Over (G i)) (hM : Poly Γ fun i => (M i).carrierModule) (hG : Poly Γ G) :
    Feas Γ (pace := pace) ans fun i => dataText (M i).carrierModule (G i) := by
  have assembled i :
      (M i).data (over i) = .ofParts (pbIdeal ⊥ (M i).carrierModule)
        (gramOn (G i).bilin (pbVec ⊥ (M i).carrierModule)) :=
    ((congrArg (LatData.ofParts _) (gramQ_eq ..)).trans ((M i).data (over i)).ofParts_eq).symm
  keep parts := pseudoText hk hι .const (.sub_bot (.en_one hk) hι) (Poly.fun_const .const hM),
    fun _ _ out => ((plain_pseudoText ..).out ..).1 out
  have ideals := parts.fst.app (.const ())
  have vectors := parts.snd.app (.const ())
  exact (step _ ((Poly.lat_data_of hk hι (e := over) hM hG ideals vectors).congr assembled)).bind
    (pure (Poly.var.mk vectors.matrix_of.transpose_sq.weaken))

@[poly] theorem Poly.lat_data {M : ∀ i, HermitianLattice (EN (k i)) (ι i)} [∀ i, (M i).Full] {G}
    {over : ∀ i, (M i).metric.Over (G i)} (hM : Poly Γ fun i => (M i).carrierModule) (hG : Poly Γ G) :
    Poly Γ fun i => (M i).data (over i) :=
  (of_plain (.dataText hk hι over hM hG) fun i => plain_dataText (M i) (over i)).fst

end QL
