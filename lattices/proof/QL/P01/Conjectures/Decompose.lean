/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Sharp.Remarks.Scale
public import QL.P01.Eight.Isometry.SharpTexts
import QL.P01.SharpEnds.Close
import QL.P01.Conjectures.Gap
import QL.P01.Eight.Isometry.Blocks
import QL.Machine.Runs.Halting
import QL.Poly.Tactic.Enc.Derive
import QL.Poly.Tactic.Reuse.Unpack

/-! # Section 31.4: two uses of the algorithm of Theorem 31.1

Search LIP for `ℤ^n`, and ΔLIP for `g Λ ⊥ (g + 1) Λ` and `Λ ⊥ g (g + 1) Λ` by the least scale of a summand. -/

public section

namespace QL.Iso

open Matrix Alg QL.Pair QL.Sharp QL.Long

/-! ## Isometry classes -/

section
variable {r : ℕ} {S S' S'' : Matrix (Fin r) (Fin r) ℚ}

theorem Isometric.exists_back (h : Isometric S S') (hS' : S'.PosDef) :
    ∃ φ, Pair.IsIsometry S' (integerVectors _) S (integerVectors _) φ := by
  obtain ⟨U, hU⟩ := id h
  obtain ⟨φ, left, right⟩ := (isIsometry_iff.1 hU).exists_inv (h.posDef hS')
  exact ⟨φ, (isIsometry_iff.1 hU).inv left right⟩

private theorem Isometric.trans (h : Isometric S S') (h' : Isometric S' S'') : Isometric S S'' := by
  obtain ⟨U, hU⟩ := h
  obtain ⟨U', hU'⟩ := h'
  exact ⟨U' * U, isIsometry_iff.2
    (by simpa only [ratM, Matrix.map_mul] using (isIsometry_iff.1 hU').mul (isIsometry_iff.1 hU))⟩

end

/-! ## The algorithms -/

@[fields] instance : Enc FormsQuery := ⟨fun x => enc (x.toGramQuery, x.G')⟩

namespace FormsQuery

variable (x : FormsQuery)

/-- The hypotheses. -/
structure Valid : Prop extends x.toGramQuery.Valid where
  posDef' : x.G'.PosDef

variable {x}

theorem Valid.first (h : x.Valid) : x.first.Valid := ⟨h.pos, h.posDef, h.eps.half⟩

theorem Valid.second (h : x.Valid) : x.second.Valid := ⟨h.pos, h.posDef', h.eps.half⟩

end FormsQuery

/-- Search LIP for two rotations of `ℤ^m`. -/
@[expose] def rotationTask : Task rotationSig where
  Valid := FormsQuery.Valid
  Ok _ _ := True
  Good x U := Isometric x.G 1 → Isometric x.G' 1 → IsIsometry x.G' x.G U
  eps x := x.ε

/-- Do the two lattices have the same least `s(P)`? -/
@[expose] def scaleTask : Task scaleSig where
  Valid := FormsQuery.Valid
  Ok _ _ := True
  Good x a := ∀ s s', IsLeastScale x.G s → IsLeastScale x.G' s' → (a ↔ s = s')
  eps x := x.ε

private theorem orthonormal {m : ℕ} {G : Matrix (Fin m) (Fin m) ℚ} {U : Blocks m} (rotation : Isometric G 1)
    (ok : U.Ok G) (good : U.Signed G) : Pair.IsIsometry 1 (integerVectors _) G (integerVectors _) (ratM U.1) :=
  have ⟨_, back⟩ := rotation.exists_back .one
  isIsometry_iff.1 ⟨(isUnit_iff_isUnit_det _).2 ok.unit, good.eq_one back⟩

private theorem implements_matchBases : rotationTask.Implements blocksTask.ans blocksTask.laws matchBases := by
  refine ⟨fun _ _ _ _ => trivial, fun x hx => ?_⟩
  refine (prob_bind_le (blocksTask.prob_ask hx.first) fun U ok good => ?_).trans_eq hx.eps.ofReal_half
  refine (prob_mono (t := ask (S := blocksSig) _) fun U' ok' => mt fun good' rotation rotation' => ?_).trans
    (blocksTask.prob_ask hx.second)
  have unit : IsUnit U'.1.det := (Task.ans_of_laws ok' hx.second).unit
  have frame := orthonormal rotation (Task.ans_of_laws ok hx.first) (not_not.1 good).2
  have frame' := orthonormal rotation' (Task.ans_of_laws ok' hx.second) good'.2
  have back := frame'.inv (g₁ := ratM U'.1⁻¹) (by simp [← Matrix.map_mul, unit]) (by simp [← Matrix.map_mul, unit])
  exact isIsometry_iff.2 (by simpa only [ratM, Matrix.map_mul] using frame.mul back)

private theorem implements_compareScales :
    scaleTask.Implements blocksTask.ans blocksTask.laws compareScales := by
  refine ⟨fun _ _ _ _ => trivial, fun x hx => ?_⟩
  refine (prob_bind_le (prob_leastScale hx.first) fun s _ least => ?_).trans_eq hx.eps.ofReal_half
  refine (prob_mono (t := leastScale _) fun s' _ => mt fun least' t t' ht ht' => ?_).trans
    (prob_leastScale hx.second)
  rw [decide_eq_true_eq, ht.unique (not_not.1 least), ht'.unique least']

variable {𝒞 : Circuits}

private theorem solves_matchBases [Lagrange.Program] (h : 𝒞.Good) :
    rotationTask.Solves 𝒞.matchBases (fun x => T 0 x.m x.m 1) fun x => T 0 1 x.m 1 := by
  refine of_calls 2 h.solves_decompose implements_matchBases (fun c => ?_)
    (fun _ _ => call_le fun _ => call_le fun _ => zero_le)
    (fun x v => .bind (.ask ⟨v.first, le_rfl, le_rfl⟩) fun _ _ =>
      .bind (.ask ⟨v.second, le_rfl, le_rfl⟩) fun _ _ => .step)
    fun _ v => v.eps
  have first (x : (Ctx.asked rotationSig rotationTask.Valid).ι) : blocksTask.Valid x.1.first := x.2.first
  have second (x : (Ctx.asked rotationSig rotationTask.Valid).ι) : blocksTask.Valid x.1.second := x.2.second
  poly [matchBases]

attribute [local poly] feas_leastScale in
private theorem solves_compareScales [Lagrange.Program] (h : 𝒞.Good) :
    scaleTask.Solves 𝒞.compareScales (fun x => T 0 x.m x.m 1) fun x => T 0 1 x.m 1 := by
  refine of_calls 2 h.solves_decompose implements_compareScales (fun c => ?_)
    (fun _ _ => call_le fun _ => call_le fun _ => zero_le)
    (fun x v => .bind (.bind (.ask ⟨v.first, le_rfl, le_rfl⟩) fun _ _ => .step_bind .step) fun _ _ =>
      .bind (.bind (.ask ⟨v.second, le_rfl, le_rfl⟩) fun _ _ => .step_bind .step) fun _ _ => .step) fun _ v => v.eps
  have first (x : (Ctx.asked scaleSig scaleTask.Valid).ι) : x.1.first.Valid := x.2.first
  have second (x : (Ctx.asked scaleSig scaleTask.Valid).ι) : x.1.second.Valid := x.2.second
  poly [compareScales]

/-! ## The two lattices -/

/-- The least values `s(P)` of the two lattices, by `isLeastScale_twoScales`. -/
theorem isLeastScale_scalePair {m g : ℕ} {S : Matrix (Fin m) (Fin m) ℚ} (hm : 1 ≤ m) (hS : S.PosDef) (hg : 2 ≤ g) :
    ∃ s, IsLeastScale (scalePair S g 0) (g ^ 2 * s) ∧ IsLeastScale (scalePair S g 1) s := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨s, small, large⟩ := isLeastScale_twoScales hS hg
  have renumber {T : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ} (hT : T.PosDef) {t} (ht : IsLeastScale T t) :
      IsLeastScale (T.reindex finSumFinEquiv finSumFinEquiv) t := by
    let E : Matrix (Fin (m + m)) (Fin m ⊕ Fin m) ℚ := (1 : Matrix _ _ ℚ).submatrix finSumFinEquiv.symm id
    have apply (y : Fin m ⊕ Fin m → ℚ) : E *ᵥ y = y ∘ finSumFinEquiv.symm := by
      simpa [E] using submatrix_mulVec_equiv 1 y (finSumFinEquiv (m := m) (n := m)).symm (.refl _)
    refine ht.of_isometry (g := E) hT ⟨?_, le_antisymm ?_ ?_⟩
    · rw [transpose_submatrix, reindex_apply, submatrix_mul_equiv, submatrix_mul_equiv]
      simp
    · exact act_le_iff.2 fun y hy i => apply y ▸ hy _
    · exact fun y hy => mem_act.2 ⟨y ∘ finSumFinEquiv, fun _ => hy _, by simp [apply, Function.comp_assoc]⟩
  exact ⟨s, renumber (posDef_twoScales hS (by omega) g.succ_pos) large,
    renumber (posDef_twoScales hS one_pos (by positivity)) small⟩

/-- They differ. -/
private theorem exists_isLeastScale_scalePair {m g : ℕ} {S : Matrix (Fin m) (Fin m) ℚ} (hm : 1 ≤ m) (hS : S.PosDef)
    (hg : 2 ≤ g) : ∃ s : Fin 2 → ℚ, s.Injective ∧ ∀ b, IsLeastScale (scalePair S g b) (s b) := by
  obtain ⟨s, large, small⟩ := isLeastScale_scalePair hm hS hg
  have s_pos : 0 < s := small.1.elim fun _ h => h.2.pos
  have lt : s < g ^ 2 * s := lt_mul_of_one_lt_left s_pos (one_lt_pow₀ (mod_cast hg) two_ne_zero)
  refine ⟨![g ^ 2 * s, s], ?_, Fin.forall_fin_two.2 ⟨large, small⟩⟩
  simp [Function.Injective, Fin.forall_fin_two, lt.ne, lt.ne']

/-! ## The programs -/

open scoped Function

/-- Section 31.4: search LIP for `ℤ^n`, within the bound of Theorem 31.1 for the steps. -/
theorem exists_rotationSearch [Lagrange.Program] (h : 𝒞.Good) :
    ∃ᵈ (P : Source) (C : ℕ), SearchesRotations P.prog C := by
  let ι := {x : FormsQuery // x.Valid ∧ x.ε = 1 / 3}
  have hx := Poly.given (x := fun x : ι => (x.1.G, x.1.G'))
  have hn := hx.fst.un_dim
  obtain ⟨steps, space, le⟩ := gauges_front hn hn (fun x => ⟨x.2.1.pos, x.2.1.pos⟩) (same := Eq on (·.1.m))
    fun _ _ e => congrArg₂ _ e e
  have hq := FormsQuery.poly_of (Γ := .given _) (x := fun x : ι => x.1)
    (GramQuery.poly_of hn hx.fst ((Poly.const (1 / 3 : ℚ)).congr (·.2.2.symm))) hx.snd
  obtain ⟨P, C, books, H⟩ := h.solvesTask _ (Circuits.via_decompose.answeredBy (S' := rotationSig) _)
    (solves_matchBases h) hq (·.2.1) steps space le
  refine ⟨P, C, books, fun n Q hn rotation Q' same => (H C le_rfl ⟨⟨⟨n, Q, 1 / 3⟩, Q'⟩,
    ⟨⟨hn, rotation.posDef .one, by norm_num [SmallEps]⟩, same.posDef (rotation.posDef .one)⟩, rfl⟩).mono
    (fun _ _ => le_rfl) (fun _ _ => T_mono (C := C) le_rfl hn le_rfl le_rfl (by omega)) (fun _ => id)
    fun _ good => good rotation (same.trans rotation)⟩

/-- An input of ΔLIP: the Gram matrices `Q 0`, `Q 1` and the matrix `Q'` to be classified. -/
private structure ChoiceInput where
  n : ℕ
  Q : Fin 2 → Matrix (Fin n) (Fin n) ℚ
  Q' : Matrix (Fin n) (Fin n) ℚ
  valid : FormsQuery.Valid ⟨⟨n, Q 0, 1 / 3⟩, Q'⟩

/-- Section 31.4: ΔLIP for the two lattices, within the bound of Theorem 31.1 for the steps. -/
theorem exists_tellsScalePairs [Lagrange.Program] (h : 𝒞.Good) : ∃ᵈ (P : Source) (C : ℕ), TellsScalePairs P.prog C := by
  have hx := Poly.given (x := fun x : ChoiceInput => (x.Q, x.Q'))
  unpack hx with hQ hQ'
  have hn := hQ'.un_dim
  obtain ⟨steps, space, le⟩ := gauges_front hn hn (fun x => ⟨x.valid.pos, x.valid.pos⟩) (same := Eq on (·.n))
    fun _ _ e => congrArg₂ _ e e
  have hq := FormsQuery.poly_of (Γ := .given _) (x := fun x : ChoiceInput => ⟨⟨_, x.Q 0, 1 / 3⟩, x.Q'⟩)
    (GramQuery.poly_of hn (hQ.app (.const 0)) (.const _)) hQ'
  obtain ⟨P, C, books, H⟩ := h.solvesTask _ (Circuits.via_decompose.answeredBy (S' := scaleSig) _)
    (solves_compareScales h) hq (·.valid) steps space le
  refine ⟨P, C, books, fun m S g Q' b hm hS hg same => ?_⟩
  have posDef := posDef_scalePair hS (one_le_two.trans hg)
  obtain ⟨s, injective, least⟩ := exists_isLeastScale_scalePair hm hS hg
  obtain ⟨_, back⟩ := same.exists_back (posDef b)
  refine (H C le_rfl ⟨_, scalePair S g, Q', ⟨le_add_right hm, posDef 0, by norm_num [SmallEps]⟩,
    same.posDef (posDef b)⟩).mono (fun _ _ => le_rfl)
    (fun _ _ => T_mono (C := C) le_rfl (le_add_right hm) le_rfl le_rfl (by omega)) (fun _ => id) fun a good => ?_
  exact Bool.eq_iff_iff.2 (((good _ _ (least 0) ((least b).of_isometry (posDef b) back)).trans injective.eq_iff).trans
    (eq_comm.trans decide_eq_true_iff.symm))

end QL.Iso
