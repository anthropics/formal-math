/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Papers.P01.FollowForms
import QL.Papers.P01.Square
import QL.P01.Square.Theorem
import QL.P01.Square.Alpha
import QL.LinAlg.Tensor.Two
import QL.LinAlg.Positive.Sup

/-! # The tests of the improvement step and the output of Proposition 22.6 in the words of the library -/

public section

namespace QL.P01

open NumberField Module Matrix Real Shape Square
open scoped Kronecker MatrixOrder

/-- The instances of the statements and of the library differ. -/
private theorem dot_eq {ι R : Type} [CommRing R] {a b : Fintype ι} (x y : ι → R) :
    @dotProduct ι R a _ _ x y = @dotProduct ι R b _ _ x y := Subsingleton.elim a b ▸ rfl

section Half

variable {F : Type} [Field F] [CharZero F] {δ : ℕ} {ν μ : Shape δ}

/-- The projection onto `V_(2ν)`. -/
private noncomputable abbrev onto (F : Type) [Field F] (ν : Shape δ) : Matrix (Tab ν × Tab ν) (Tab ν × Tab ν) F :=
  (projOf (Vsq ν ℚ)).map Rat.cast

private theorem mem_Vsq {x : Tab ν × Tab ν → F} : x ∈ Vsq ν F ↔ onto F ν *ᵥ x = x := by
  rw [onto, projOf_Vsq, ← submatrix_map, submatrix_mulVec_equiv, Equiv.symm_symm, Equiv.comp_symm_eq, pr,
    ← mem_extQ_iff, extQ_VW]
  rfl

omit [CharZero F] in
private theorem onto_dot (x y : Tab ν × Tab ν → F) : onto F ν *ᵥ x ⬝ᵥ y = x ⬝ᵥ onto F ν *ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, ← transpose_map, transpose_projOf]

private theorem onto_mem (x : Tab ν × Tab ν → F) : onto F ν *ᵥ x ∈ Vsq ν F := by
  rw [mem_Vsq, mulVec_mulVec, onto, ← Rat.coe_castHom, ← Matrix.map_mul, projOf_mul_self]

private theorem Vsq_eq_range :
    Vsq ν F = .span F (Set.range fun γ => tensorOfTwo (wordVal ν.len γ) (wordVal ν.len γ)) := by
  refine le_antisymm (Vsq_eq_span.le.trans (Submodule.span_le.2 ?_)) (Submodule.span_le.2 ?_)
  · rintro _ ⟨_, ⟨z, γ, -, rfl⟩, rfl⟩
    exact Set.mem_of_eq_of_mem (funext fun _ => mul_mul_mul_comm ..)
      (Submodule.smul_mem _ (z * z) (Submodule.subset_span ⟨γ, rfl⟩))
  · rintro _ ⟨γ, rfl⟩
    have : wordVal (ν + ν).len γ ∈ V (ν + ν) F := yM_mulVec_ssVal (ν := ν + ν) γ ▸ yMat_mulVec_mem _
    rwa [wordVal_add] at this

/-- The tensor in `V_(2ν)` with the values of `u` is the form `u ∘ R'_∅`. -/
private theorem half_iff (h : μ = ν + ν) (u : SST μ → F) (P : Matrix (SST ν) (SST ν) F → Prop) :
    (∃ G : Matrix (Tab ν) (Tab ν) F,
      G.uncurry ∈ Submodule.span F (Set.range fun γ => tensorOfTwo (wordVal ν.len γ) (wordVal ν.len γ)) ∧
      (∀ γ, wordVal ν.len γ ⬝ᵥ G *ᵥ wordVal ν.len γ = u ⬝ᵥ ssVal μ γ) ∧ P ((yM ν F)ᵀ * G * yM ν F)) ↔
      P (formOf (ssR F (sqProj h)) u) := by
  subst h
  let e := (Tab.cast (rfl : ν + ν = ν + ν)).trans (Tab.addEquiv ν ν)
  let w := u ᵥ* (1 : Matrix _ (Tab ν × Tab ν) F).submatrix (fun Q : SST (ν + ν) => e Q.1) id
  have value (x) : w ⬝ᵥ x = u ⬝ᵥ fun Q => x (e Q.1) := by
    rw [← dotProduct_mulVec]
    exact congrArg _ (funext fun Q => congrFun (one_mulVec x) _)
  have flag (γ) : w ⬝ᵥ tensorOfTwo (wordVal ν.len γ) (wordVal ν.len γ) = u ⬝ᵥ ssVal (ν + ν) γ :=
    (value _).trans (congrArg _ (funext fun Q => (congrFun (wordVal_add γ) Q.1).symm))
  have form (G : Matrix (Tab ν) (Tab ν) F) (x y) : x ⬝ᵥ G *ᵥ y = G.uncurry ⬝ᵥ tensorOfTwo x y :=
    (tensorOfTwo_dotProduct_eq x y G.uncurry).symm.trans (dotProduct_comm ..)
  have pulled : (yM ν F)ᵀ * Matrix.ofPairs (onto F ν *ᵥ w) * yM ν F = formOf (ssR F (sqProj rfl)) u := by
    refine ext_iff_mulVec.2 fun b => dotProduct_eq _ _ fun a => ?_
    rw [dotProduct_comm, dotProduct_comm _ a, form_pull, formOf_apply, form, ← kronecker_mulVec_tensorOfTwo]
    refine (onto_dot w _).trans ((value _).trans (congrArg _ (funext fun Q => ?_)))
    refine .trans ?_ (yMat_mulVec_apply _ Q)
    rw [mulVec_mulVec, mulVec_mulVec, yM_mul_ssMap_map (sqProj_mem rfl)]
    rfl
  rw [← Vsq_eq_range, ← pulled]
  refine ⟨fun ⟨G, mem, values, small⟩ => ?_, fun small =>
    ⟨Matrix.ofPairs (onto F ν *ᵥ w), onto_mem w, fun γ => ?_, small⟩⟩
  · have agree x (hx : x ∈ Vsq ν F) : G.uncurry ⬝ᵥ x = w ⬝ᵥ x :=
      Submodule.span_le (p := LinearMap.eqLocus (dotProductBilin F F G.uncurry) (dotProductBilin F F w)) |>.2
        (by rintro _ ⟨γ, rfl⟩; exact (form ..).symm.trans ((values γ).trans (flag γ).symm)) (Vsq_eq_range.le hx)
    have same : G.uncurry = onto F ν *ᵥ w := dotProduct_eq _ _ fun x => by
      rw [← mem_Vsq.1 mem, onto_dot, agree _ (onto_mem x), onto_dot]
    exact same ▸ small
  · rw [form, ← flag]
    exact (onto_dot w _).trans (congrArg _ (mem_Vsq.1 (Vsq_eq_range.ge (Submodule.subset_span ⟨γ, rfl⟩))))

end Half

variable {k δ g j : ℕ} {U : LatData (EN k) (Fin δ)} (mem : g ∈ Set.Ioo 0 δ) (two : 2 ≤ j)
include two

theorem isPure_iff {y : SST ((2 * j) • ω δ g) → EN k} :
    IsPure (g := g) (j := j) (yM ((2 * j) • ω δ g) (EN k) *ᵥ y) ↔ (calculus U mem j).Pure y := by
  have columns : ((2 * j) • ω δ g).cols = 2 * j := by simp [cols_ω mem.1 mem.2.le]
  let φ : Fin (2 * j) ≃ Fin ((2 * j) • ω δ g).cols := (finCongr columns.symm).trans Fin.revPerm
  let σ : Matching (fun _ : Fin (2 * j) => g) ((2 * j) • ω δ g).len := .ofEquiv φ fun _ => len_smul_ω mem.2.le _
  have read (A : Tab ((2 * j) • ω δ g)) (i : Fin (2 * j)) : column (ν := (2 * j) • ω δ g) A i = (A (φ i)).1 :=
    dite_eq_left (i.2.trans_eq columns.symm)
  have matched (A B) : (∀ i : Fin (2 * j), column (ν := (2 * j) • ω δ g) A i = (B i).1) ↔ A = σ.word δ B := by
    exact ⟨fun h => Word.ext (φ.surjective.forall.2 fun i => (read A i).symm.trans
      ((h i).trans (Matching.ofEquiv_word ..).symm)), fun h i => (read A i).trans (h ▸ Matching.ofEquiv_word ..)⟩
  have same : (yM _ (EN k) *ᵥ y) ∘ σ.word δ = (yM _ (EN k) *ᵥ y) ∘ powEquiv mem (2 * j) :=
    Matching.comp_word_eq _ _ (yMat_mulVec_mem y)
  have killed {R} (h : AreSquareMaps R) := (h.killed_iff (hg := mem) (yM _ (EN k) *ᵥ y)).trans
    (c := (calculus U mem j).Pure y) (by
      simp only [← kronecker_mulVec_tensorOfTwo, ← ssMap_mulVec_eq_zero_iff (Alpha.R_mem _)]
      exact ⟨fun h α ne => h α.1 (fun e => ne (Subtype.ext e)) α.2,
        fun h α ne even => h ⟨α, even⟩ fun e => ne (congrArg Subtype.val e)⟩)
  refine ⟨fun ⟨R, y', maps, tensor, zero⟩ => (killed maps).1 ?_, fun pure => ?_⟩
  · exact same.symm.trans (funext fun B => tensor _ B ((matched ..).2 rfl)).symm ▸ zero
  · obtain ⟨R, maps, -⟩ := theorem_21_2b δ g (2 * j) mem.1 mem.2 (by omega)
    exact ⟨R, _, maps, fun A B h => ((matched ..).1 h).symm ▸ congrFun same.symm B, (killed maps).2 pure⟩

omit two in
theorem isSmallOnHalf_iff (_ : 2 ≤ j) {u : SST ((2 * j) • ω δ g) → EN k} {b : ℚ} :
    IsSmallOnHalf (g := g) (j := j) U.lat u b ↔
      AbsLe ((calculus U mem j).lift₀ u) ((b : EN k) • (calculus U mem j).L'.T) := by
  let P (X : Matrix (SST (j • ω δ g)) (SST (j • ω δ g)) (EN k)) : Prop := ∀ (v : Place (EN k)) a,
    |quad (X.map v) a| ≤ b * quad ((ssForm (j • ω δ g) U.T).map v) a
  have symm (v : Place (EN k)) : (((b : EN k) • ssForm (j • ω δ g) U.T).map v).IsSymm :=
    ((U.weylN _).totPos.isSymm.smul _).map v
  refine .trans (b := P (iota0 _ δ g j u)) (.trans ?_ (half_iff (two_mul_smul j _) u P)) ?_
  · refine exists_congr fun G => and_congr .rfl
      (and_congr (forall_congr' fun γ => iff_of_eq (congrArg _ (dot_eq ..))) ?_)
    have pulled (v : Place (EN k)) (G : Matrix (Tab (j • ω δ g)) (Tab (j • ω δ g)) (EN k)) (a) :
        quad (((yM _ (EN k))ᵀ * G * yM _ (EN k)).map v) a = yM _ ℝ *ᵥ a ⬝ᵥ G.map v *ᵥ yM _ ℝ *ᵥ a := by
      rw [Matrix.map_mul, Matrix.map_mul, transpose_map, yM_map, quad_apply, form_pull]
    refine forall_congr' fun v => .trans (b := ∀ a, |yM _ ℝ *ᵥ a ⬝ᵥ G.map v *ᵥ yM (j • ω δ g) ℝ *ᵥ a| ≤
      b * yM _ ℝ *ᵥ a ⬝ᵥ wordMat _ (U.lat.metric.gram v) *ᵥ yM (j • ω δ g) ℝ *ᵥ a)
      ⟨fun h a => h _ (yMat_mulVec_mem a), fun h z hz => yMat_mulVec_coord (ν := j • ω δ g) hz ▸ h _⟩
      (forall_congr' fun a => ?_)
    rw [pulled v G, ssForm, pulled, ← wordMat_map, U.over v]
    rfl
  · refine .trans (forall_congr' fun v => ?_) forall_and
    change _ ↔ (iota0 _ δ g j u).map v ≤ ((b : EN k) • ssForm _ U.T).map v ∧
      (-iota0 _ δ g j u).map v ≤ ((b : EN k) • ssForm _ U.T).map v
    rw [le_iff_quad ((isSymm_iota0 u).map v) (symm v), le_iff_quad ((isSymm_iota0 u).neg.map v) (symm v), ← forall_and]
    simp [abs_le', quad_apply, Matrix.map_smul_ringHom, Matrix.map_neg, smul_mulVec, neg_mulVec]

omit two in
/-- `IsQuadric` with the types of the library, for any instances. -/
private structure Printed {ν : Shape δ} (a : Fintype (SST ν)) (b : DecidableEq (SST ν)) (pure : (Tab ν → EN k) → Prop)
    (S : HermitianLattice (EN k) (SST ν)) (Θ μ : ℚ) (q : Matrix (SST ν) (SST ν) (EN k)) (χ : SST ν → EN k)
    (G : Matrix (SST ν) (SST ν) (EN k)) : Prop where
  symm : q.IsSymm
  integral : S.HasIntegralValues q
  functional : χ ∈ dualModule S.carrierModule
  metric : TotPos (q + ((Θ : EN k) ^ 24)⁻¹ • vecMulVec χ χ)
  vanishes : ∀ y, QL.IsFlagTensor ν.len y → (fun Q => y Q.1) ⬝ᵥ q *ᵥ (fun Q => y Q.1) = 0
  upper : ∀ (v : Place (EN k)) p, IsUnitFlag ν.len (U.lat.metric.gram v) p →
    ‖complexValue (atPlace v χ) fun Q => p Q.1‖ ≤ 5 / 4 * (Θ ^ 12 * μ)
  lower : ∀ (v : Place (EN k)) (p : Tab ν → ℝ), IsUnitFlag ν.len (U.lat.metric.gram v) (fun A => p A) →
    3 / 4 * (Θ ^ 12 * μ) ≤ |atPlace v χ ⬝ᵥ fun Q => p Q.1|
  trace : TotPos G ∧ ∀ v : Place (EN k), ((G.map v)⁻¹ * (q + ((Θ : EN k) ^ 24)⁻¹ • vecMulVec χ χ).map v).trace ≤ 1 ∧
    ∀ p, IsUnitFlag ν.len (U.lat.metric.gram v) p → hermitianProduct (G.map v) (fun Q => p Q.1) ≤ Θ * μ ^ 2
  lines : ∀ y ∈ V ν (EN k), y ≠ 0 →
    0 < (Metric.ofE _ metric).degree (S.intersection (.span _ {fun Q => y Q.1})) → pure y

theorem isQuadric_iff {Θ μ : ℚ} (pos : 0 < Θ) (pos' : 0 < μ)
    {q G : Matrix (SST ((2 * j) • ω δ g)) (SST ((2 * j) • ω δ g)) (EN k)} {χ : SST ((2 * j) • ω δ g) → EN k} :
    IsQuadric (g := g) (j := j) U.lat (calculus U mem j).L.toHermitianLattice Θ μ q χ G ↔
      (calculus U mem j).IsQuadric Θ μ q χ G := by
  have move {a b} (a' b') (h : Printed (U := U) (ν := (2 * j) • ω δ g) a b IsPure (U.weyl _).lat Θ μ q χ G) :
      Printed (U := U) (ν := (2 * j) • ω δ g) a' b' IsPure (U.weyl _).lat Θ μ q χ G := by
    rwa [Subsingleton.elim a' a, Subsingleton.elim b' b]
  have scaled : ((Θ : EN k) ^ 24)⁻¹ • vecMulVec χ χ = Descent.chiSq Θ χ := by
    rw [Descent.chiSq, ← pow_mul]
    push_cast
    rw [one_div]
  have unit {v : Place (EN k)} {p : Tab ((2 * j) • ω δ g) → ℂ} (hp : IsUnitFlag _ (U.lat.metric.gram v) p) :
      (fun Q => p Q.1) ∈ unitFlags _ (U.T.map v) := ⟨p, U.over v ▸ hp, rfl⟩
  have metric (h h') : Metric.ofE (q + ((Θ : EN k) ^ 24)⁻¹ • vecMulVec χ χ) h = .ofE (q + Descent.chiSq Θ χ) h' := by
    congr 2
  have read {F : Type} [Field F] (y : SST ((2 * j) • ω δ g) → F) : (fun Q => (yM _ F *ᵥ y) Q.1) = y :=
    funext (yMat_mulVec_apply y)
  have compact := (calculus U mem j).L.compact
  refine .trans
    (b := Printed (U := U) (ν := (2 * j) • ω δ g) inferInstance inferInstance IsPure (U.weyl _).lat Θ μ q χ G)
    ⟨fun h => move _ _ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩,
      fun h => have h := move _ _ h; ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩⟩ ⟨fun h => ?_, fun h => ?_⟩
  · refine ⟨h.symm, h.integral, h.functional, scaled ▸ h.metric, fun y flag => ?_,
      fun v => supFun_le (by positivity) ?_, fun v x hx => ?_,
      ⟨h.trace.1, by positivity, fun v => scaled ▸ (h.trace.2 v).1, fun v => supForm_le (by positivity) ?_⟩,
      fun y ne long => (isPure_iff mem two).1 (h.lines _ (yMat_mulVec_mem y)
        (fun e => ne (yMat_injective (e.trans (mulVec_zero _).symm))) ?_)⟩
    · simpa only [yMat_mulVec_apply] using h.vanishes _ (isFlagSS_iff.1 flag)
    · rintro _ ⟨p, hp, rfl⟩
      exact h.upper v p (U.over v ▸ hp)
    · have real : yM ((2 * j) • ω δ g) ℂ *ᵥ (fun Q => (x Q : ℂ)) = fun A => ((yM _ ℝ *ᵥ x) A : ℂ) := by
        ext
        simp [mulVec, dotProduct]
      exact read x ▸ h.lower v _ (U.over v ▸ real ▸ mem_unitFlags_iff_yM.1 hx)
    · rintro _ ⟨p, hp, rfl⟩
      exact_mod_cast (h.trace.2 v).2 p (U.over v ▸ hp)
    · rw [← metric h.metric, ← read y] at long
      exact long
  · refine ⟨h.symm, h.val, h.mem, scaled ▸ h.pos, fun y ⟨z, γ, unit, e⟩ => h.flag _ ⟨z, γ, unit, e ▸ rfl⟩,
      fun v p hp => (le_supFun (compact v) _ (unit hp)).trans (h.sup_le v), fun v p hp => h.le_abs v _ (unit hp),
      ⟨h.trace.pos, fun v => ⟨scaled ▸ h.trace.trace_le v, fun p hp => ?_⟩⟩, fun y hy ne long => ?_⟩
    · exact_mod_cast (le_supForm (compact v) _ (unit hp)).trans (h.trace.sup_le v)
    · have back := yMat_mulVec_coord hy
      rw [metric _ h.pos] at long
      rw [← back]
      exact (isPure_iff mem two).2 (h.lines _ (fun e => ne (back.symm.trans (by rw [e, mulVec_zero]))) long)

end QL.P01
