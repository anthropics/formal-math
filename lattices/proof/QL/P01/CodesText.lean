/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.HBD17.Main
public import QL.P01.Codes.Rotation
public import QL.P01.Pair.Spec
import QL.P01.Eight.Isometry.Blocks
import QL.P01.Pair.Reduced

/-! # The algorithm of Corollary 42.6 (a)

It calls the algorithm of Theorem 31.1 twice, forms two strings on `I × I` and runs Babai's algorithm on them. -/

public section

namespace QL.Codes

open Matrix Pair Alg
open scoped Pointwise

/-- Two strings on `I × I`, for `I = Fin k`. -/
structure StringQuery where
  k : ℕ
  c : Matrix (Fin k) (Fin k) ℕ
  c' : Matrix (Fin k) (Fin k) ℕ

/-- `τ` is an isomorphism of the two strings. -/
abbrev StringQuery.Iso (q : StringQuery) : (Fin q.k → Fin q.k) → Prop := IsStringIso q.c q.c'

/-- The two strings. -/
abbrev Reduced.query {m : ℕ} (d : Reduced m) : StringQuery := ⟨m * 2, d.2.1, d.2.2⟩

variable {m : ℕ} (q : ℕ) (S : Matrix (Fin m) (Fin m) ℚ)

/-- `L` is isometric to `C + qℤ^m` for a code with trivial hull. -/
structure LipQuery.Valid (x : LipQuery) : Prop extends x.toGramQuery.Valid where
  two_le : 2 ≤ x.q
  code : ∃ C : Code x.q x.m, hull C = ⊥ ∧ ∃ φ, IsIsometry 1 (latA C) x.G (integerVectors _) φ
  posDef' : x.G'.PosDef

attribute [fields] encLipQuery

/-- `q L^♯` -/
noncomputable abbrev scaledDual : Submodule ℤ (Fin m → ℚ) := (q : ℤ) • Pair.sharp S (integerVectors _)

/-- The call to the algorithm of Theorem 31.1 for `Y`. -/
@[expose, reducible] noncomputable def hullCall (ε : ℚ) : GramQuery :=
  let B := basisMat (hullLat q S (integerVectors _))
  ⟨m, Bᵀ * S * B, ε⟩

/-- The answer is the result of `reduce`. -/
@[expose, reducible] def reduceSig : Interface := ⟨LipQuery, fun x => Option (Reduced x.m)⟩

/-- The isometries `L → L'` correspond to the isomorphisms of the strings. -/
@[expose] def reduceTask : Task reduceSig where
  Valid := LipQuery.Valid
  Ok x o := ∀ d ∈ o, Set.BijOn d.map {τ | d.query.Iso τ}
    {φ | IsIsometry x.G (integerVectors _) x.G' (integerVectors _) φ}
  Good x o := o = none → ∀ φ, ¬IsIsometry x.G (integerVectors _) x.G' (integerVectors _) φ
  eps x := x.ε

/-- The output of `conclude`. -/
@[expose] noncomputable def found (o : Option (Reduced m)) : Option (Matrix (Fin m) (Fin m) ℚ) :=
  o.bind fun d => (Bab16.graphIso (A := ℕ) d.2.1 d.2.2).map d.map

/-- The answer is an isometry, or "none". -/
@[expose, reducible] def lipSig : Interface := ⟨LipQuery, fun x => Option (Matrix (Fin x.m) (Fin x.m) ℚ)⟩

/-- An isometry `L → L'` is found if there is one. -/
@[expose] def lipTask : Task lipSig where
  Valid := LipQuery.Valid
  Ok x o := ∀ φ ∈ o, IsIsometry x.G (integerVectors _) x.G' (integerVectors _) φ
  Good x o := o = none → ∀ φ, ¬IsIsometry x.G (integerVectors _) x.G' (integerVectors _) φ
  eps x := x.ε

variable {q S}

private theorem isBasis_basisMat {Y : Submodule ℤ (Fin m → ℚ)} [Y.IsLattice ℚ] : IsBasis (basisMat Y)ᵀ Y ℚ :=
  isBasis_rankBasis (Fintype.card_fin m)

theorem act_basisMat {Y : Submodule ℤ (Fin m → ℚ)} [Y.IsLattice ℚ] : act (basisMat Y) (integerVectors _) = Y :=
  isBasis_basisMat.act_std

private theorem isLattice_hullLat [NeZero q] (hS : S.PosDef) : (hullLat q S (integerVectors _)).IsLattice ℚ := by
  have hq : (q : ℚ) ≠ 0 := NeZero.ne _
  have := isLattice_sharp hS (L := integerVectors _)
  have : ((q : ℤ) • Pair.sharp S (integerVectors _)).IsLattice ℚ := isLattice_zsmul (NeZero.ne _)
  exact isLattice_act (g₁ := (q : ℚ) • 1) (by simp [smul_smul, hq])

theorem valid_hullCall [NeZero q] (hm : 1 ≤ m) (hS : S.PosDef) {ε} (hε : SmallEps ε) : (hullCall q S ε).Valid :=
  have := isLattice_hullLat (q := q) hS
  ⟨hm, isBasis_basisMat.exists_inv.elim fun _ e => posDef_conj hS e.1, hε⟩

private theorem part_spec {L K : Submodule ℤ (Fin m → ℚ)} (hL : L.FG) (hK : K.FG) {y} (hy : y ∈ L ⊔ K) :
    part L K y ∈ L ∧ y - part L K y ∈ K := by
  refine ⟨(isBasis_zgen hL).latticePoint_mem _, (isBasis_zgen hK).spannedLattice_eq.le ?_⟩
  have listed : Fin.append (zgen L) (zgen K) = Sum.elim (zgen L) (zgen K) ∘ finSumFinEquiv.symm :=
    funext (Fin.addCases (by simp) (by simp))
  rw [part, listed]
  exact sub_latticePoint_intSolve_mem finSumFinEquiv.symm
    (sup_le_sup (isBasis_zgen hL).spannedLattice_eq.ge (isBasis_zgen hK).spannedLattice_eq.ge hy)

private theorem IsIsometry.left_inv {L L'} {B : Matrix (Fin m) (Fin m) ℚ} (hB : IsIsometry 1 L S L' B) :
    IsIsometry S L' 1 L (Bᵀ * S) := hB.inv hB.form (mul_eq_one_comm.1 hB.form)

/-- Step 2: the matrix that is computed is that of the projection onto `C` along `C^⊥`. -/
theorem isProj_projMat [NeZero q] {C : Code q m} (hC : hull C = ⊥) {B}
    (hB : IsIsometry 1 (latA C) S (integerVectors _) B) :
    IsProj C (projMat q (scaledDual q S) B B⁻¹) := by
  obtain ⟨P, hP, -⟩ := exists_isProj hC
  obtain ⟨hY, -, -, hs⟩ := rotation hC hB
  have hK : act B (latA (dualCode C)) = (q : ℤ) • Pair.sharp S (integerVectors _) := by
    rw [← smul_sharp_latA, act_smul, (hB.sharp .one).onto]
  convert hP
  ext i j
  obtain ⟨part_mem, x, hx, rest⟩ := part_spec (L := integerVectors _)
    (K := act B (latA (dualCode C))) Submodule.IsLattice.fg
    (Submodule.IsLattice.fg.map _) (y := B *ᵥ Pi.single j 1) (hK ▸ hs.ge (hY.mulVec_mem (single_mem_integerVectors j)))
  obtain ⟨z, hz, coords⟩ := mem_latA.1 ((IsIsometry.left_inv hB).mulVec_mem part_mem)
  obtain ⟨w, hw, rfl⟩ := mem_latA.1 hx
  have split : ratV (z + w) = ratV (Pi.single j 1) := by
    replace rest := congrArg ((Bᵀ * S) *ᵥ ·) rest
    simp only [LinearMap.coe_restrictScalars, mulVecLin_apply, mulVec_sub, ← coords, mulVec_mulVec, hB.form,
      one_mulVec] at rest
    ext k
    simpa [ratV, Pi.single_apply, eq_sub_iff_add_eq'] using congrFun rest k
  have classes : ((fun k => (z k : ZMod q)) + fun k => (w k : ZMod q)) = Pi.single j 1 := funext fun k => by
    simpa [Pi.single_apply] using congrArg (Int.cast : _ → ZMod q) (congrFun (ratV_injective split) k)
  have column := congrFun (hP.mulVec_add hz hw) i
  rw [classes] at column
  rw [hK, mulVec_single_one] at coords
  simpa [projMat, inv_eq_left_inv hB.form, ← coords] using column.symm

/-- The permutation `Ŝ`, on the numbers of the elements of `I`. -/
private def hatFin (σ : Equiv.Perm (Fin m)) (a : Fin m → Fin 2) : Fin (m * 2) → Fin (m * 2) :=
  finProdFinEquiv.permCongr (hat σ a)

private theorem signedOf_hatFin (σ : Equiv.Perm (Fin m)) (a) : signedOf (hatFin σ a) = signedMat ℚ σ a := by
  ext k i; simp [signedOf, hatFin, signedMat, hat]

private theorem iso_iff [NeZero q] {P P' : Matrix (Fin m) (Fin m) (ZMod q)} {τ} :
    StringQuery.Iso ⟨_, stringMat P, stringMat P'⟩ τ ↔
      ∃ σ a, τ = hatFin σ a ∧ signedMat _ σ a * P * (signedMat _ σ a)ᵀ = P' := by
  have inj : Function.Injective fun o : Option (ZMod q) => o.elim 0 (·.val + 1) := by
    rintro (_ | _) (_ | _) <;> simp [(ZMod.val_injective q).eq_iff]
  constructor
  · rintro ⟨hτ, h⟩
    obtain ⟨τ, rfl⟩ : ∃ τ' : Equiv.Perm (Signed m), finProdFinEquiv.permCongr τ' = τ :=
      ⟨finProdFinEquiv.permCongr.symm (.ofBijective τ hτ), by rw [Equiv.apply_symm_apply]; rfl⟩
    replace h (x y) : string P' (τ x) (τ y) = string P x y :=
      inj (by simpa only [stringMat, of_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.symm_symm]
        using h (finProdFinEquiv x) (finProdFinEquiv y))
    obtain ⟨σ, a, rfl⟩ := exists_eq_hat h
    exact ⟨σ, a, rfl, conj_eq_iff.2 h⟩
  · rintro ⟨σ, a, rfl, h⟩
    exact ⟨Equiv.bijective _, fun x y => by simp only [stringMat, hatFin, of_apply, Equiv.permCongr_apply,
      Equiv.symm_apply_apply, conj_eq_iff.1 h]⟩

private theorem signedMat_inj {σ σ' : Equiv.Perm (Fin m)} {a a'} (h : signedMat ℚ σ a = signedMat ℚ σ' a') :
    σ = σ' ∧ a = a' := by
  have e (i) : σ i = σ' i ∧ a i = a' i := by
    have := congrFun₂ h (σ i) i
    simp only [signedMat, of_apply, ite_true] at this
    generalize a i = s, a' i = t at this
    split_ifs at this with h
    · fin_cases s <;> fin_cases t <;> simp [h] <;> norm_num at this
    · simp at this
  exact ⟨Equiv.ext fun i => (e i).1, funext fun i => (e i).2⟩

/-- Step 3, end: the isometries `L → L'` correspond to the isomorphisms of the strings. -/
private theorem bijOn_map [NeZero q] {C C' : Code q m} (hC : hull C = ⊥) (hC' : hull C' = ⊥) {S' B B'}
    (hB : IsIsometry 1 (latA C) S (integerVectors _) B) (hB' : IsIsometry 1 (latA C') S' (integerVectors _) B') :
    let d : Reduced m := ((B', B⁻¹),
      stringMat (projMat q (scaledDual q S) B B⁻¹), stringMat (projMat q (scaledDual q S') B' B'⁻¹))
    Set.BijOn d.map {τ | d.query.Iso τ} {φ | IsIsometry S (integerVectors _) S' (integerVectors _) φ} := by
  have key {A} := isIsometry_latA_iff hC hC' (isProj_projMat hC hB) (isProj_projMat hC' hB') (A := A)
  rw [inv_eq_left_inv hB.form] at key ⊢
  have cancel (A) : B'ᵀ * S' * (B' * A * (Bᵀ * S)) * B = A := by
    simp only [← Matrix.mul_assoc, hB'.form, Matrix.one_mul]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ S, hB.form, Matrix.mul_one]
  refine ⟨fun τ h => ?_, fun τ h τ' h' same => ?_, fun φ hφ => ?_⟩
  · obtain ⟨σ, a, rfl, h'⟩ := iso_iff.1 h
    exact (hB'.mul (key.2 ⟨σ, a, signedOf_hatFin .., h'⟩)).mul (IsIsometry.left_inv hB)
  · obtain ⟨σ, a, rfl, -⟩ := iso_iff.1 h
    obtain ⟨σ', a', rfl, -⟩ := iso_iff.1 h'
    have signed : signedOf (hatFin σ a) = signedOf (hatFin σ' a') :=
      (cancel _).symm.trans ((congrArg (_ * · * _) same).trans (cancel _))
    rw [signedOf_hatFin, signedOf_hatFin] at signed
    obtain ⟨rfl, rfl⟩ := signedMat_inj signed
    rfl
  · obtain ⟨σ, a, h, h'⟩ := key.1 (((IsIsometry.left_inv hB').mul hφ).mul hB)
    refine ⟨_, iso_iff.2 ⟨σ, a, rfl, h'⟩, ?_⟩
    rw [Reduced.map, signedOf_hatFin, ← h, Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.1 hB.form,
      Matrix.mul_one, ← Matrix.mul_assoc, mul_eq_one_comm.1 hB'.form, Matrix.one_mul]

private theorem sure_frame [NeZero q] (hm : 1 ≤ m) (hS : S.PosDef) {ε} (hε : SmallEps ε) :
    (frame S (hullLat q S (integerVectors _)) ε).Sure blocksTask.ans
    (act · (integerVectors _) = hullLat q S (integerVectors _)) := by
  refine .step_bind ?_
  rintro _ ⟨V, hV, out⟩
  obtain rfl := out_step.1 out
  have := isLattice_hullLat (q := q) hS
  rw [act_mul, act_std_iff.2 ((isUnit_iff_isUnit_det _).2 (hV (valid_hullCall hm hS hε)).unit), act_basisMat]

private theorem prob_frame [NeZero q] (hm : 1 ≤ m) (hS : S.PosDef) {ε} (hε : SmallEps ε) {φ : Matrix (Fin m) (Fin m) ℚ}
    (hφ : IsIsometry 1 (integerVectors _) S (hullLat q S (integerVectors _)) φ) :
    (frame S (hullLat q S (integerVectors _)) ε).prob blocksTask.laws (fun B => ¬Bᵀ * S * B = 1) ≤ .ofReal ε := by
  have := isLattice_hullLat (q := q) hS
  have v := valid_hullCall (q := q) hm hS hε
  obtain ⟨E, e, e'⟩ := isBasis_basisMat (Y := hullLat q S (integerVectors _)).exists_inv
  refine (prob_mono (t := ask (S := blocksSig) _) fun V o => mt fun g => ?_).trans (blocksTask.prob_ask v)
  rw [← g.2.eq_one (((IsIsometry.mk rfl act_basisMat).inv e e').mul hφ)]
  simp only [transpose_mul, Matrix.mul_assoc]

private theorem implements_reduce : reduceTask.Implements blocksTask.ans blocksTask.laws reduce := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  all_goals
    have : NeZero x.q := ⟨by have := hx.two_le; omega⟩
    have hε := hx.eps.half
    obtain ⟨C₀, hC₀, φ₀, hφ₀⟩ := hx.code
    obtain ⟨hY, -, -, hs⟩ := rotation hC₀ hφ₀
  · refine .step_bind <| .step_bind <| (sure_frame hx.pos hx.posDef hε).bind fun B hB =>
      .step_bind <| .step_bind <| .step_bind <| .step_bind <|
      (sure_frame hx.pos hx.posDef' hε).bind fun B' hB' => .step_bind ?_
    split_ifs with test
    swap
    · exact .pure nofun
    refine .step_bind (.step_bind (.step_bind (.pure ?_)))
    rintro _ ⟨⟩
    obtain ⟨unit, unit', hs'⟩ := by simpa only [decide_eq_true_eq] using test
    obtain ⟨C, hC, h⟩ := exists_code hs ⟨unit, hB⟩
    obtain ⟨C', hC', h'⟩ := exists_code hs' ⟨unit', hB'⟩
    exact bijOn_map hC hC' h h'
  · by_cases h : ∃ φ, IsIsometry x.G (integerVectors _) x.G' (integerVectors _) φ
    · obtain ⟨φ, hφ⟩ := h
      obtain ⟨hY', hs'⟩ := isIsometry_hullLat (q := x.q) hx.posDef hφ
      have first := prob_frame hx.pos hx.posDef hε hY
      have second := prob_frame hx.pos hx.posDef' hε (hY'.mul hY)
      refine (prob_bind.trans wp_step).trans_le <| (prob_bind.trans wp_step).trans_le <|
        (prob_bind_le first (r' := .ofReal (x.ε / 2 : ℚ) + 0) fun B _ hB => ?_).trans_eq ?_
      rotate_left
      · rw [add_zero, ← ENNReal.ofReal_add] <;> simp [reduceTask, hx.eps.1.le, div_nonneg]
      · iterate 4 refine (prob_bind.trans wp_step).trans_le ?_
        refine prob_bind_le second fun B' _ hB' => (prob_eq_zero (.step_bind ?_)).le
        rw [ite_eq_left (decide_eq_true ⟨not_not.1 hB, not_not.1 hB', hs'.1 hs⟩)]
        exact .step_bind (.step_bind (.step_bind (.pure fun hn => hn nofun)))
    · exact (prob_eq_zero fun _ _ hn => hn fun _ φ hφ => h ⟨φ, hφ⟩).trans_le zero_le

/-- Two calls to the algorithm of Theorem 31.1, in rank `m`. -/
theorem asks_reduce (x : LipQuery) {ans} :
    (reduce x).Asks ans fun g => g = hullCall x.q x.G (x.ε / 2) ∨ g = hullCall x.q x.G' (x.ε / 2) :=
  have call {S} : (frame S (hullLat x.q S (integerVectors _)) (x.ε / 2)).Asks ans (· = hullCall x.q S (x.ε / 2)) :=
    .step_bind (.bind (.ask rfl) fun _ _ => .step)
  .step_bind <| .step_bind <| .bind (call.mono fun _ => .inl) fun _ _ =>
    .step_bind <| .step_bind <| .step_bind <| .step_bind <| .bind (call.mono fun _ => .inr) fun _ _ => .step_bind <| by
      split_ifs
      exacts [.step_bind (.step_bind (.step_bind .pure)), .pure]

/-! The last part makes no call and returns `found o`. -/

theorem yields_conclude (o : Option (Reduced m)) : Yields ⊤ ⊤ 0 (conclude o) (found o) 0 := by
  cases o
  exacts [.pure, (Bab16.yields_graphIso ..).1.first .step]

theorem out_conclude {X : Interface} (o : Option (Reduced m)) {ans : AllowedAnswers X} {a} :
    (conclude o).compute.Out ans a ↔ a = found o :=
  out_compute.trans (yields_conclude o).out_iff

theorem wp_conclude {X : Interface} (o : Option (Reduced m)) {E : Fn X} {f} :
    (conclude o).compute.wp E 0 f = f (found o) := by
  rw [compute, wp_subst, show (fun q : Empty => _) = (Laws.on (S := noInterface) ⊤).fn 0 from funext fun q => q.elim]
  refine le_antisymm (wp_le_const fun a out => ?_) (yields_conclude o).out.le_wp_on
  rw [(yields_conclude o).sure a (out.mono fun _ _ _ => trivial)]

/-- Babai's algorithm finds an isomorphism of the two strings, or there is none. -/
private theorem graphIso_spec (d : Reduced m) : (Bab16.graphIso (A := ℕ) d.2.1 d.2.2 = none ∧ ∀ τ, ¬d.query.Iso τ) ∨
    ∃ τ, d.query.Iso τ ∧ Bab16.graphIso (A := ℕ) d.2.1 d.2.2 = some τ :=
  (Bab16.yields_graphIso (A := ℕ) d.2.1 d.2.2).2.imp
    (And.imp_right fun apart τ iso => apart (.ofBijective τ iso.1) iso.2)
    fun ⟨τ, iso, answer⟩ => ⟨τ, ⟨τ.bijective, iso⟩, answer⟩

/-- Corollary 42.6 (a): outputs and probability. -/
theorem implements_lip : lipTask.Implements blocksTask.ans blocksTask.laws lip := by
  have h := implements_reduce
  refine ⟨fun x v => ?_, fun x v => le_trans ?_ (h.prob x v)⟩
  · rintro _ ⟨o, out, last⟩ φ found
    obtain ⟨d, hd, found⟩ := Option.mem_bind_iff.1 ((out_conclude o).1 last ▸ found)
    obtain ⟨τ, answer, rfl⟩ := Option.mem_map.1 found
    obtain ⟨fails, -⟩ | ⟨σ, iso, answer'⟩ := graphIso_spec d
    · exact (Option.not_mem_none τ (fails ▸ answer)).elim
    · exact (h.sure x v o out d hd).mapsTo (Option.mem_unique answer' answer ▸ iso)
  · rw [lip, bind_eq, prob_bind]
    simp only [prob_def, wp_conclude]
    refine prob_mono (P := fun o => ¬lipTask.Good x (found o)) ?_
    rintro (_ | d) out bad good
    · exact bad fun _ => good rfl
    refine bad fun fails φ hφ => ?_
    obtain ⟨τ, iso, -⟩ := (h.sure x v _ (out.mono fun _ _ => Task.ans_of_laws) d rfl).surjOn hφ
    obtain ⟨-, apart⟩ | ⟨σ, -, answer⟩ := graphIso_spec d
    · exact apart τ iso
    · simp [found, answer] at fails

theorem asks_lip {x : LipQuery} {ans ok} (h : (reduce x).Asks ans ok) : (lip x).Asks ans ok :=
  h.bind fun _ _ => .none

end QL.Codes
