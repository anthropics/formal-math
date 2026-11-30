/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Exact.FindPoly
public import QL.P01.Oracle.GivenSolver
import QL.P01.Data.PolyZGiven
import QL.P01.Lemmas.LatticeOver
import QL.P01.Data.Check.Text
public import QL.P01.Exact.Find
import QL.Run.Inside.Det
import QL.Data.Matrix.Definite
import QL.Poly.Tactic.Reuse.Keep
public import QL.Data.Read.Reads

/-! # Verify and Find on module lattices (Construction 24.6)

A module lattice is a valid `FiltQuery`. -/

public section

namespace QL

open Alg Given

namespace FiltQuery

variable {x : FiltQuery} (h : x.Valid)

/-- Verify accepts `(Λ, (Y_i), π)`. -/
@[expose] def Valid.Verify [Part3.Apps] (Y : x.Chain) (π : x.Cert) : Prop := h.overO.Verify h.under Y π

theorem Valid.verify_sure [Part3.Apps] {S : Interface} {ans : AllowedAnswers S} (Y π) :
    (x.verify Y π).Sure ans fun b => b ↔ h.Verify Y π :=
  h.plain_overText.sure_bind (LatData.verify_abides _ _).sure

include h in
/-- Verify halts. -/
theorem Valid.exists_out_verify [Part3.Apps] (Y π) : ∃ b, (x.verify (S := noInterface) Y π).Out ⊤ b :=
  have finite :=
    LatData.verify_wp (U := h.overO) (tr := h.under) (S := noInterface) (E := .det nofun 0) Fn.good_det 1 Y π
  (exists_out_det one_ne_zero (ne_top_of_le_ne_top (by finiteness) finite)).imp fun _ out =>
    ⟨_, (h.plain_overText.out ..).2 rfl, out.mono nofun⟩

theorem Valid.out_find {ap : ApproxText} {ans o} :
    (x.find ap).Out ans o ↔ (h.overO.find h.under (ap _ _)).Out ans o := by
  simp [find, h.plain_overText.out]

theorem Valid.judge_sure {S : Interface} {ans : AllowedAnswers S} {D : x.Chain → Alg S Bool} {P : x.Chain → Prop}
    (test : ∀ Y, (D Y).Sure ans fun b => b ↔ P Y) (yes : Bool) (Y π) :
    (x.judge D yes Y π).Sure ans fun b => b ↔ h.Verify Y π ∧ (P Y ↔ yes) := by
  refine (h.verify_sure Y π).bind fun b verdict => ?_
  split_ifs with accepted
  · exact (test Y).bind fun b result => .pure (by simp [verdict.1 accepted, ← result])
  · exact .pure (by simpa using fun verified => (accepted (verdict.2 verified)).elim)

/-- The canonical filtration of `U` is that of `Λ` (Lemma 15.7). -/
theorem Valid.map_under : h.overO.lat.termSpans.map h.under = filtrationOf x.q.G := by
  have hb := Given.Valid.realizes h
  obtain ⟨e, e'⟩ := (h.isLatticeOver hb).term_eq (hb.isModLat h)
  refine List.map_injective_iff.2 hb.latOf_injective ?_
  rw [hb.map_filtrationOf, HermitianLattice.termSpans, List.map_map, List.map_map, e]
  refine List.map_congr_left fun i _ => (h.latOf_under _).trans ?_
  exact (congrArg (fun W : h.overO.lat.Saturated => imageZ _ W.1)
    (HermitianLattice.Saturated.saturatedCut_span _)).trans
    (e' i)

include h in
/-- `N ≤ n`, `δ ≤ 2k`, and `δ ≥ k`. -/
theorem Valid.bounds : 2 ^ halfLog x.n ≤ x.n ∧ x.k ≤ overRank x.r x.n ∧ overRank x.r x.n ≤ 2 * x.k := by
  obtain ⟨a, ha⟩ := h.pow_two
  have e : 2 ^ halfLog x.n = (x.n + 1) / 2 := ha ▸ two_pow_halfLog
  have : 1 ≤ x.n := ha ▸ Nat.one_le_two_pow
  rw [overRank, Nat.le_div_iff_mul_le (by positivity), h.rank_eq]
  exact ⟨by omega, Nat.mul_le_mul_left _ (by omega),
    Nat.div_le_of_le_mul (by nlinarith [show x.n ≤ 2 * 2 ^ halfLog x.n by omega])⟩

variable (hk : 1 ≤ x.k)
include h hk

theorem Valid.one_le_overRank : 1 ≤ overRank x.r x.n := hk.trans h.bounds.2.1

/-- Proof of Theorem A (b): Verify accepts no other chain (trusted form: `ModuleLattices.Verifier.only`). -/
theorem Valid.Verify.eq [Part3.Apps] {Y : x.Chain} {π : x.Cert} (v : h.Verify Y π) :
    Y = filtrationOf x.q.G :=
  (LatData.Verify.eq (h.one_le_overRank hk) v).trans h.map_under

/-- By Theorem A (b), a filtration that Find returns is correct for all answers of the sampling oracle, whatever the
algorithm in the place of Approx returns (trusted form: `ModuleLattices.findIsCorrect`). -/
theorem Valid.find_sure [Part3.Apps] (ap : ApproxText) :
    (x.find ap).Sure ⊤ fun o => o.1 = filtrationOf x.q.G ∧ h.Verify o.1 o.2 :=
  h.plain_overText.sure_bind (LatData.find_verify.mono fun _ v => ⟨Valid.Verify.eq h hk v, v⟩)

end FiltQuery

variable {Γ : Ctx} {x : Γ.ι → FiltQuery} {hx : ∀ i, (x i).Valid}

theorem Poly.un_filtQuery_n (hv : ∀ i, (x i).Valid) (hk : ∀ i, 1 ≤ (x i).k) (h : Poly Γ x) :
    PolyU Γ fun i => (x i).n :=
  .of_le (FiltQuery.poly_n h) (Given.poly_G (FiltQuery.poly_q h)).enum_of_matrix.enumCard fun i => by
    rw [Enumeration.card_fin, (hv i).rank_eq]; exact Nat.le_mul_of_pos_left _ (hk i)

variable (hx) (hk : ∀ i, 1 ≤ (x i).k) (hp : Poly Γ x)
include hx hk hp

theorem un_overDegree : PolyU Γ fun i => 2 ^ halfLog (x i).n := (hp.un_filtQuery_n hx hk).un_two_pow_halfLog

theorem enum_overRank : PolyEnum Γ fun i => Fin (overRank (x i).r (x i).n) :=
  Poly.enum_div (un_overDegree hx hk hp) (Given.poly_G (FiltQuery.poly_q hp)).enum_of_matrix

variable {hx}

theorem poly_overO : Poly Γ fun i => (hx i).overO := .overO (hp.un_filtQuery_n hx hk) (FiltQuery.poly_q hp)

/-- What serves all terms of the chains, from the value of the text of Lemma 15.7. -/
theorem poly_underData (value : Poly Γ fun i =>
    ((hx i).overO, ((x i).q.toZ (x i).n).coordMat (halfLog (x i).n), (x i).q.overBasis (x i).n)) : Poly Γ fun i =>
      (((x i).q.overBasis (x i).n)⁻¹, fun j => ((x i).q.toZ (x i).n).toE (halfLog (x i).n) (Pi.single j 1)) :=
  .underData (e := hx) (hp.un_filtQuery_n hx hk) (FiltQuery.poly_q hp) value.snd.fst value.snd.snd

/-- The terms of the chains are written from these data. -/
theorem poly_under (data : Poly Γ fun i =>
    (((x i).q.overBasis (x i).n)⁻¹, fun j => ((x i).q.toZ (x i).n).toE (halfLog (x i).n) (Pi.single j 1))) :
    Poly (Γ.all fun i => Submodule (EN (halfLog (x i).n)) (Fin (overRank (x i).r (x i).n) → EN (halfLog (x i).n)))
      fun p => (hx p.1).under p.2.1 :=
  .under (hp.un_filtQuery_n hx hk).weaken (FiltQuery.poly_q hp).weaken data.weaken .var

variable (hx) in
theorem feas_overText {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} {pace : Pace} :
    Feas Γ (pace := pace) ans fun i => (x i).q.overText (x i).n :=
  .overText (hp.un_filtQuery_n hx hk) (FiltQuery.poly_q hp) hx

variable (hx) in
/-- Theorem A, first sentence: Verify is a deterministic polynomial-time algorithm. -/
theorem Feas.verifyQuery {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {pace : Pace} {Y : ∀ i, (x i).Chain} {π : ∀ i, (x i).Cert} (hY : Poly Γ Y) (hπ : Poly Γ π) :
    Feas Γ (pace := pace) ans fun i => (x i).verify (Y i) (π i) :=
  (feas_overText hx hk hp).plain_bind (fun i => (hx i).plain_overText) fun {P} value =>
    .share (poly_underData (Γ := Γ.ext _ P) (fun p => hk p.1) hp.weaken value) fun data =>
      .verify (Γ := (Γ.ext _ P).ext _ _) (U := fun p => (hx p.1.1).overO) (tr := fun p => (hx p.1.1).under)
        (un_overDegree hx hk hp).weaken.weaken (enum_overRank hx hk hp).weaken.weaken value.fst.weaken
        (poly_under (Γ := (Γ.ext _ P).ext _ _) (hx := fun p => hx p.1.1) (fun p => hk p.1.1) hp.weaken.weaken data)
        (fun p => (hx p.1.1).one_le_overRank (hk p.1.1)) hY.weaken.weaken hπ.weaken.weaken

omit hx hk hp

/-- The nonzero module lattices. -/
abbrev ModLat : Type := {x : FiltQuery // x.Valid ∧ 1 ≤ x.k}

/-- The nonzero module lattices, given by their encodings; bounds are polynomials in `X n k` and `β`. -/
@[expose, reducible] def modLats (X : ℕ → ℕ → ℕ) : Ctx :=
  .two ModLat (fun x => enc x.1) (fun x => X x.1.n x.1.k) fun x => leafCount x.1

theorem poly_modLats {X : ℕ → ℕ → ℕ} : Poly (modLats X) fun x => x.1 := ⟨.inp, .two_of_two⟩

theorem pbd_modLats {X : ℕ → ℕ → ℕ} : PBd (modLats X) fun x => X x.1.n x.1.k := .one_of_two

/-- The number `(2kn)^(k²) β`, in which the certificates are measured, is at least `32`. -/
theorem ModLat.large (x : ModLat) : 2 ^ 5 ≤ (2 * x.1.k * x.1.n) ^ x.1.k ^ 2 * leafCount x.1 := by
  obtain ⟨x, valid, hk⟩ := x
  have hn : 0 < x.n := (Nat.two_pow_pos _).trans_le valid.bounds.1
  have hr : 0 < x.r := valid.rank_eq ▸ Nat.mul_pos hk hn
  have base : 2 ≤ (2 * x.k * x.n) ^ x.k ^ 2 := le_trans (by nlinarith) (Nat.le_self_pow (Nat.pow_pos hk).ne' _)
  have bits : 8 + 8 ≤ leafCount x :=
    (add_le_add (eight_le_leafCount x.q.G ⟨0, hr⟩) (eight_le_leafCount x.q.Z ⟨0, hr⟩)).trans x.leafCount_matrices_le
  exact le_trans (by decide) (Nat.mul_le_mul base bits)

/-! ## Verify on arbitrary strings

A string is a tree `w : BinaryTree`. Whether it is the encoding of an object of a given type is tested in polynomial
time. -/

theorem Poly.un_filtQuery_r (h : Poly Γ x) : PolyU Γ fun i => (x i).r :=
  (Given.poly_G (FiltQuery.poly_q h)).enum_of_matrix.un

theorem Poly.un_filtQuery_k (h : Poly Γ x) : PolyU Γ fun i => (x i).k :=
  h.share fun h => h.un_filtQuery_r.un_div (FiltQuery.poly_n h)

/-- The exponent `n` of the last test is at most `r` unless `r = 0`. -/
private theorem FiltQuery.valid_iff {x : FiltQuery} : x.Valid ↔ x.n = 2 ^ x.n.log2 ∧ x.r = x.k * x.n ∧ x.q.G.PosDef ∧
    (∀ i j, ∃ z : ℤ, x.q.Z i j = z) ∧ x.q.Z.transpose * x.q.G * x.q.Z = x.q.G ∧ x.q.Z ^ min x.r x.n = -1 := by
  have e (h : x.r = x.k * x.n) : x.q.Z ^ min x.r x.n = x.q.Z ^ x.n := by
    rcases x.k.eq_zero_or_pos with k | k
    · exact Matrix.ext fun i => (i.2.trans_eq (h.trans (by rw [k, zero_mul]))).not_ge (Nat.zero_le _) |>.elim
    · rw [min_eq_right (h ▸ Nat.le_mul_of_pos_left _ k)]
  exact ⟨fun ⟨⟨a, ha⟩, h, b, c, d, f⟩ => ⟨by rw [ha, Nat.log2_two_pow], h, b, c, d, (e h).trans f⟩,
    fun ⟨a, h, b, c, d, f⟩ => ⟨⟨_, a⟩, h, b, c, d, (e h).symm.trans f⟩⟩

theorem Poly.filtQuery_valid (h : Poly Γ x) : Poly Γ fun i => (x i).Valid := by
  refine h.share ?_
  keep h
  have hn := FiltQuery.poly_n h
  have hG := (Given.poly_G (FiltQuery.poly_q h))
  have hZ := (Given.poly_Z (FiltQuery.poly_q h))
  have hr := hG.enum_of_matrix
  have h1 : Poly Γ fun _ => (1 : ℚ) := const 1
  exact ((hn.eq ((const 2).nat_pow hn.un_log2)).and'
    ((h.un_filtQuery_r.toPoly.eq (h.un_filtQuery_k.toPoly.nat_mul hn)).and'
    (hG.posDef.and' ((forall_enum hr (forall_enum hr.weaken (hZ.weaken.weaken.mapp var.weaken var).rat_isInt)).and'
    (((h1.matrix_mul hr (h1.matrix_mul hr (transpose hr hZ) hG) hZ).eq hG).and'
    ((h1.matrix_pow hZ (h.un_filtQuery_r.un_min_left hn)).eq (h1.matrix_one hr).matrix_neg)))))).congr_iff
    fun _ => FiltQuery.valid_iff.symm

/-- Whether a string spells a query is decided in polynomial time. -/
theorem Reads.filtQuery : Reads Γ fun _ => FiltQuery := .of_dec .filtQuery

end QL
