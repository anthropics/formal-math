/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Exact.Verifier
import QL.P01.Data.Check.Text
import QL.P01.Approx.Output
import QL.P01.Data.Invariants
import QL.P01.Maps.TextTime
import QL.P01.Weyl.Dim
import QL.Poly.Tactic.Reuse.Keep
import QL.P01.Shape.Poly
import QL.P01.Data.Input.Place
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
public import QL.Run.Short.Basic
import QL.Num.Logs.Basic

/-! # The verifier runs in polynomial time; bit lengths (Proposition 24.1) -/

public section

namespace QL

open Shape

variable {Γ : Ctx} {k δ g m N : Γ.ι → ℕ} {η q₁ r₁ q₂ r₂ : Γ.ι → ℚ} {U : ∀ i, LatData (EN (k i)) (Fin (δ i))}
  {c : ∀ i, Claim (EN (k i)) (δ i)}

namespace Poly

/-- The number `c_g` from the number `y`, which is polynomially bounded. -/
private theorem expWithin_exponent {y : Γ.ι → ℚ} (hm : PolyU Γ m) (hη : Poly Γ η) (hr₁ : Poly Γ r₁) (hr₂ : Poly Γ r₂)
    (hy : Poly Γ y) (formula : ∀ i, y i = -(m i / N i) *
      (q₁ i * QL.logWithin (r₁ i) (η i / 16) + q₂ i * QL.logWithin (r₂ i) (η i / 16)) + 7 / 4 * m i * η i)
    (h : ∀ i, 0 < η i ∧ η i ≤ 1 ∧ |q₁ i| ≤ 1 ∧ |q₂ i| ≤ 1) : Poly Γ fun i => QL.expWithin (y i) (η i / 16) := by
  have one {q : Γ.ι → ℚ} (h : ∀ i, |q i| ≤ 1) : PBdR Γ fun i => q i :=
    (PBdR.natCast (.const 1)).of_le fun i => by rw [Nat.cast_one, abs_one]; exact_mod_cast h i
  have h₁ := one fun i => (abs_of_pos (h i).1).trans_le (h i).2.1
  have lg {r : Γ.ι → ℚ} (hr : Poly Γ r) : PBdR Γ fun i => QL.logWithin (r i) (η i / 16) :=
    ((PLog.ratCast hr).abs.add h₁.abs).of_le fun i => by
      have := abs_logWithin_sub_le (r i) (ε := η i / 16) (by linarith [(h i).1])
      push_cast at this
      grind
  refine expWithin hy ?_ (hη.rat_div (const _))
  refine ((((PBdR.natCast hm.bd).div_natCast (n := N)).neg.mul (((one fun i => (h i).2.2.1).mul (lg hr₁)).add
    ((one fun i => (h i).2.2.2).mul (lg hr₂)))).add
    ((((PBdR.natCast (.const 7)).div_natCast (n := fun _ => 4)).mul (.natCast hm.bd)).mul h₁)).abs.ceil.of_le
      fun i => ?_
  rw [formula, Nat.ceil_le, ← Rat.cast_le (K := ℝ)]
  push_cast
  exact Nat.le_ceil _

theorem claim_bases (hc : Poly Γ c) : Poly Γ fun i => (c i).bases := by poly

private theorem claim_rest (hc : Poly Γ c) : Poly Γ fun i => ((c i).m, (c i).φ) :=
  snd (p := fun i => ((c i).bases, (c i).m, (c i).φ)) hc

variable (hk : PolyU Γ fun i => 2 ^ k i) (hι : PolyEnum Γ fun i => Fin (δ i))
include hk hι

private theorem claim_𝒲 (hc : Poly Γ c) : Poly Γ fun i => (c i).𝒲 := by poly [claim_bases, Claim.𝒲]

/-- The spans are formed once; a family is independent if its span has the dimension of its length. -/
theorem claim_wellFormed (hc : Poly Γ c) : Poly Γ fun i => (c i).WellFormed := by
  have one := en_one hk
  have symm : Poly Γ fun i => ∀ g, ((c i).φ g).IsSymm :=
    forall_enum hι.inner (hc.claim_rest.snd.weaken.app var).isSymm
  have spans := claim_𝒲 hk hι hc
  refine spans.share ?_
  keep spans
  have lengths : Poly Γ fun i => (c i).bases.map List.length := hc.claim_bases.list_map var.list_length
  have ranks : Poly Γ fun i => (c i).𝒲.map fun S : Submodule _ _ => Module.finrank (EN (k i)) S :=
    spans.list_map (un_finrank one.weaken var).toPoly
  have independent : Poly Γ fun i => ∀ l ∈ (c i).bases, LinearIndependent (EN (k i)) l.get :=
    (lengths.eq ranks).congr_iff fun i => by
      rw [Claim.𝒲, List.map_map, List.map_inj_left]
      refine forall₂_congr fun l _ => ?_
      rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank, Set.range_list_get]
      rfl
  exact ((hι.un.un_pow 2).toPoly.nat_le hc.claim_rest.fst).and' <| independent.and' <|
    ((sub_bot one hι).list_mem spans).and' (((sub_top one hι).list_mem spans).and' symm)

omit hι in
private theorem claim_exponent {l l' : Γ.ι → ℕ} (hc : Poly Γ c) (hη : Poly Γ η) (hg : Poly Γ g) (hl : Poly Γ l)
    (hl' : Poly Γ l') (h₁ : Poly Γ r₁) (h₂ : Poly Γ r₂) :
    Poly Γ fun i => (c i).exponent (η i) (g i) (l i) (l' i) (r₁ i) (r₂ i) := by
  have hm := hc.claim_rest.fst
  have hN := hk.toPoly
  poly [Claim.exponent]

omit hk hι in
private theorem claim_bound {P : Γ.ι → List (ℕ × ℚ)} (hm : PolyU Γ fun i => (c i).m) (hη : Poly Γ η)
    (hw : Poly Γ fun i => (QL.lastLe (P i) (g i), QL.firstGt (P i) (g i)))
    (hy : Poly Γ fun i => (c i).exponent (η i) (g i) (QL.lastLe (P i) (g i)).1 (QL.firstGt (P i) (g i)).1
      (QL.logWithin (QL.lastLe (P i) (g i)).2 (η i / 16)) (QL.logWithin (QL.firstGt (P i) (g i)).2 (η i / 16)))
    (h : ∀ i, 0 < η i ∧ η i ≤ 1 ∧ g i < δ i ∧ (c i).WellFormed ∧ P i = (U i).corners (c i).𝒲) :
    Poly Γ fun i => (c i).bound (η i) (P i) (g i) := by
  refine expWithin_exponent hm hη hw.fst.snd hw.snd.snd hy (fun _ => rfl) fun i => ?_
  obtain ⟨h₀, h₁, hg, ⟨-, -, hb, ht, -⟩, corners⟩ := h i
  obtain ⟨A, B, left, right, a, b, -⟩ := (U i).exists_polygonOf_eq hb ht hg
  rw [← Nat.cast_le (α := ℚ)] at a
  rw [← Nat.cast_lt (α := ℚ)] at b
  simp only [corners, left, right, LatData.point]
  refine ⟨h₀, h₁, ?_, ?_⟩ <;> rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith)), div_le_one (by linarith)] <;>
    linarith

end Poly

/-- The test made before a string is read as a claim: `m ≥ δ²`, and there is room for the matrices `φ_g`. -/
private def Readable (δ : ℕ) (v : BinaryTree) : Prop :=
  δ ^ 2 ≤ dec v.tl.hd ∧ ∀ g : Inner δ, (dimV ((dec v.tl.hd : ℕ) • ω δ g.1) : ℚ) ≤ leafCount v

private theorem Claim.readable {k δ : ℕ} {c : Claim (EN k) δ} (h : δ ^ 2 ≤ c.m) : Readable δ (enc c) := by
  rw [Readable, show dec (enc c).tl.hd = c.m from dec_enc _]
  refine ⟨h, fun g => Nat.cast_le.2 ?_⟩
  rw [dimV_eq_card, ← Enumeration.card_eq]
  exact (card_lt_leafCount (c.φ g)).le.trans ((leafCount_apply_le c.φ g).trans (le_add_left (le_add_left le_rfl)))

private theorem Readable.work_le {δ : ℕ} {v : BinaryTree} (h : Readable δ v) (g : Inner δ) :
    work ((dec v.tl.hd : ℕ) • ω δ g.1) ≤ leafCount v ^ 2 :=
  (work_smul_ω_le g.2 g.1.2 h.1).trans (Nat.pow_le_pow_left (Nat.cast_le.1 (h.2 g)) 2)

/-- Proof of 24.1 (a): `rk L_(m,g) ≤ β'`, and `1 + m ≤ rk L_(m,g)` by Weyl's dimension formula. -/
private theorem un_exponent (hc : Poly Γ c) : PolyU (Γ.all fun i => Inner (δ i)) (fun p => (c p.1).m) ∧
    PBd (Γ.all fun i => Inner (δ i)) fun p => Fintype.card (SST ((c p.1).m • ω (δ p.1) p.2.1.1)) :=
  have form : Poly (Γ.all fun i => Inner (δ i)) fun p => (c p.1).φ p.2.1 := hc.claim_rest.snd.weaken.app .var
  have order := PolyEnum.card form.enum_of_matrix
  ⟨.of_le hc.claim_rest.fst.weaken order fun p =>
    (Nat.le_add_left ..).trans ((one_add_le_dimV p.2.1.2 p.2.1.1.2 _).trans_eq (dimV_eq_card _)), order.bd⟩

/-- A square matrix is read; its indices are listed once. -/
private theorem PolyDec.square {J α : Γ.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, Enc.Injective (J i)]
    [∀ i, DecidableEq (J i)] [∀ i, Enc (α i)] [∀ i, Dec (α i)] (hJ : PolyEnum Γ J) (h : PolyDec Γ α) :
    PolyDec Γ fun i => Matrix (J i) (J i) (α i) :=
  hJ.weaken.share fun listed => (matrix listed listed (h.feed Ctx.Le.refl.ext.ext.ext .var)).app Poly.var.weaken

section
variable {w : Γ.ι → BinaryTree} (hk : PolyU Γ fun i => 2 ^ k i) (hι : PolyEnum Γ fun i => Fin (δ i))
  (two : ∀ i, 2 ≤ δ i) (hw : Poly Γ w)
include hι hw

private theorem Poly.readable : Poly Γ fun i => Readable (δ i) (w i) :=
  have hm := PolyDec.nat.app hw.val_tl.val_hd
  ((hι.un.un_pow 2).toPoly.nat_le hm).and' (forall_enum hι.inner (by poly))

include hk

private theorem Poly.dec_claim (h : ∀ i, Readable (δ i) (w i)) : Poly Γ fun i => (dec (w i) : Claim (EN (k i)) (δ i)) :=
  have hm := PolyDec.nat.app hw.val_tl.val_hd
  have tableaux := Flags.enum (Γ := Γ.all fun i => Inner (δ i)) <| .ofShape (by poly)
      ((hw.leafCount.pow 2).weaken.of_le fun p => (h p.1).work_le _)
  ((PolyDec.pi hι (.en hk)).list.list.app hw.val_hd).mk
    (hm.mk ((PolyDec.dpi hι.inner (.square tableaux (.en hk.weaken))).app hw.val_tl.val_tl))

open Classical in
/-- The string is read, once, and the first tests are made. -/
private theorem Poly.read_claim : Poly Γ fun i =>
    (Function.partialInv QL.enc (w i)).filter fun c : Claim (EN (k i)) (δ i) => c.WellFormed := by
  have test := spells_of_test (P := fun i (c : Claim (EN (k i)) (δ i)) => c.WellFormed) hw (readable hι hw)
    (fun i ⟨_, e, formed⟩ => e ▸ Claim.readable formed.1) (by poly [dec_claim]) (by poly [claim_wellFormed])
  have claim : Poly (Γ.sub fun i => Spells (w i) fun c : Claim (EN (k i)) (δ i) => c.WellFormed) fun p =>
      (dec (w p.1) : Claim (EN (k p.1)) (δ p.1)) := hw.weakenSub.of_enc fun p => (spells_iff_dec.1 p.2).1.symm
  refine (ite (b := fun i => Option.some (dec (w i))) (b' := fun _ => Option.none) test claim.some none).congr fun i =>
    Option.ext fun c => ?_
  rw [Claim.read_eq_some, Option.ite_none_right_eq_some]
  exact ⟨fun ⟨spelt, e⟩ => Option.some.inj e ▸ spells_iff_dec.1 spelt,
    fun ⟨e, formed⟩ => ⟨⟨c, e, formed⟩, e ▸ congrArg Option.some (dec_enc c)⟩⟩

variable {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} {pace : Pace}
omit hw

omit hι in
private theorem Poly.scaled {ι : Γ.ι → Type} [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)]
    {b : Γ.ι → ℚ} {T : ∀ i, Matrix (ι i) (ι i) (EN (k i))} (hb : Poly Γ b) (hT : Poly Γ T) :
    Poly Γ fun i => (b i : EN (k i)) • T i :=
  hT.matrix_smul ((Poly.field_ratCast (.en_one hk) hb).weaken.ring_mul .var)

omit hk in
/-- Proof of 24.1 (a): as `m ≥ δ²`, Lemma C.8 (b) applies to the lattices `L_(m,g)`. -/
private theorem flags_inner (hc : Poly Γ c) (formed : ∀ i, (c i).WellFormed) :
    Flags (Γ.all fun i => Inner (δ i)) fun p => (c p.1).m • ω (δ p.1) p.2.1.1 :=
  .ofShape (by poly) <|
    ((un_exponent hc).2.pow 2).of_le fun p => dimV_eq_card _ ▸ work_smul_ω_le p.2.1.2 p.2.1.1.2 (formed p.1).1

/-- The numbers `c_g`. -/
private theorem Feas.boundText {P : Γ.ι → List (ℕ × ℚ)} (hη : Poly Γ η) (hc : Poly Γ c) (hP : Poly Γ P)
    (h : ∀ i, 0 < η i ∧ η i ≤ 1) (corners : ∀ i, (c i).WellFormed ∧ P i = (U i).corners (c i).𝒲) :
    Feas Γ (pace := pace) ans fun i => (c i).boundText (η i) (P i) := by
  keep points : Poly Γ fun i (g : Inner (δ i)) => (lastLe (P i) g.1, firstGt (P i) g.1) :=
    .lam hι.inner ((hP.weaken.lastLe Poly.var.val.fin_val).mk (hP.weaken.firstGt Poly.var.val.fin_val))
  keep logs : Poly Γ fun i (g : Inner (δ i)) =>
      (logWithin (lastLe (P i) g.1).2 (η i / 16), logWithin (firstGt (P i) g.1).2 (η i / 16)) := by
    have w := points.member
    have ε := (hη.rat_div (.const 16)).weaken (α := fun i => Inner (δ i)) (P := fun _ _ => True)
    exact .lam hι.inner ((w.fst.snd.logWithin ε).mk (w.snd.snd.logWithin ε))
  keep exponents : Poly Γ fun i (g : Inner (δ i)) => (c i).exponent (η i) g.1 (lastLe (P i) g.1).1 (firstGt (P i) g.1).1
      (logWithin (lastLe (P i) g.1).2 (η i / 16)) (logWithin (firstGt (P i) g.1).2 (η i / 16)) := by
    have w := points.member
    exact .lam hι.inner (.claim_exponent hk.weaken hc.weaken hη.weaken Poly.var.val.fin_val w.fst.fst w.snd.fst
      logs.member.fst logs.member.snd)
  exact step _ (.lam hι.inner (.claim_bound (un_exponent hc).1 hη.weaken points.member exponents.member
    fun p => ⟨(h _).1, (h _).2, p.2.1.1.2, corners _⟩))

/-- The last line but one has given the numbers `c_g`. -/
private theorem Feas.passes {L : ∀ i (g : Inner (δ i)), LatData (EN (k i)) (SST ((c i).m • ω (δ i) g.1))}
    {b : ∀ i, Inner (δ i) → ℚ} (hc : Poly Γ c) (hL : Poly Γ L) (hb : Poly Γ b) : Feas Γ (pace := pace) ans fun i =>
      (Test.valued (L i) (c i).φ).bind fun x => (Test.positive true (c i).φ).bind fun y =>
        (Test.le (c i).φ fun g => (b i g : EN (k i)) • (L i g).T).bind fun z =>
          Alg.step [24, 1, 5] (if x && y && z then some (c i) else none) := by
  have inner := hι.inner
  have form : Poly (Γ.all fun i => Inner (δ i)) fun p => (c p.1).φ p.2.1 := hc.claim_rest.snd.weaken.app .var
  have lattice : Poly (Γ.all fun i => Inner (δ i)) fun p => L p.1 p.2.1 := hL.weaken.app .var
  have bound := Poly.scaled hk.weaken (hb.weaken.app .var) (LatData.poly_T lattice)
  have index := form.enum_of_matrix
  have valued := test_valued (ans := ans) (pace := pace) (F := fun i => (c i).φ) hk inner index form lattice
  have definite := test_positive (ans := ans) (pace := pace) (F := fun i => (c i).φ) hk inner index form true
  have le := test_le (ans := ans) (pace := pace) (F := fun i => (c i).φ)
    (G := fun i g => (b i g : EN (k i)) • (L i g).T) hk inner index form bound
  exact valued.bind <| definite.weaken.bind <| le.weaken.weaken.bind <| step _ <|
    .ite' ((Poly.var.weaken.weaken.bool_and Poly.var.weaken).bool_and .var).eq_true hc.some.weaken⁺ .none

include two hw in
/-- Proof of Proposition 24.1 (a): the algorithm accepts or rejects in time polynomial in the bit length of its input;
the set, the exponent and the matrices are any string. The degree and the rank can be read off `U`
(`Poly.lat_degree`). -/
theorem Feas.verifier (hU : Poly Γ U) (hη : Poly Γ η) (h : ∀ i, 0 < η i ∧ η i ≤ 1) :
    Feas Γ (pace := pace) ans fun i => (U i).verifier (η i) (w i) := by
  classical
  refine step_option (.read_claim hk hι hw) (.pure .none) ?_
  enter c hc read
  have formed i : (c i).WellFormed := (Claim.read_eq_some.1 (read i)).2
  refine (Computed.latText (.of_enum hι.inner) (flags_inner hι hc formed) hk (.of_enum hι) hU).feas.bind ?_
  enter L hL lattices
  refine (test_vertices hk hι hU hc.claim_bases).bind ?_
  enter V hV found
  refine (boundText (U := U) hk hι hη hc (hV.list_map Poly.var.snd) h fun i => ⟨formed i, ?_⟩).bind ?_
  · rw [((Test.plain_vertices _ (formed i).2.2.1 (formed i).2.2.2.1).out ..).1 (found i), List.map_map,
      LatData.corners, Claim.𝒲, ← HermitianLattice.map_vertexBases, List.map_map]
    rfl
  enter b hb numbers
  exact passes hk hι hc hL hb

end

open scoped MatrixOrder in
/-- Proof of 24.1 (b): if `n` bounds the degrees of the saturated submodules, it bounds the values of `p_𝒲`; therefore
`φ_g ≤ X T` for `log X = 2m (n + 1)`, and `X ≤ 2 ^ (4m (n + 1))`. -/
private theorem Certificate.bounds {k δ m n : ℕ} {U : LatData (EN k) (Fin δ)} {𝒲 : Finset U.lat.Saturated} {η : ℝ}
    {φ : ∀ g : Inner δ, Matrix (SST (m • ω δ g.1)) (SST (m • ω δ g.1)) (EN k)}
    (h : Certificate U.lat 𝒲 η m φ) (hn : ∀ W : U.lat.Saturated, U.lat.metric.degree W.1 ≤ n) (g : Inner δ) :
    (U.weyl (m • ω δ g.1)).lat.HasIntegralValues (φ g) ∧
      ∀ v : Place (EN k), NormLe ((U.weyl (m • ω δ g.1)).T.map v) ((φ g).map v) (2 ^ (4 * m * (n + 1))) := by
  have integral := h.integral g
  have le := h.le g
  rw [← U.lat_weyl] at integral le
  have values : U.lat.polygonOf 𝒲 g.1 ≤ n := U.lat.degree.polygonOf_le h.bot h.top (u := fun _ => n)
    (fun _ _ => (two_mul _).ge) (fun W _ => hn W) (g.1.2.le.trans (U.lat.rk_fin).ge)
  have factor : Real.exp (2 * m * (U.lat.polygonOf 𝒲 g.1 + η)) ≤ 2 ^ (4 * m * (n + 1)) :=
    calc _ ≤ Real.exp (2 * m * (n + 1)) := by gcongr; exact h.η_le
      _ = Real.exp (2 * m * (n + 1) : ℕ) := by push_cast; rfl
      _ ≤ _ := (Real.exp_natCast_le_two_pow _).trans_eq (by ring)
  exact ⟨integral.val, fun v => normLe_of_le ((U.weyl _).pos v) (integral.totPos v).posSemidef
    ((le v).trans (smul_le_smul_of_nonneg_right factor ((U.weyl _).pos v).posSemidef.nonneg))⟩

/-- Proof of Proposition 24.1 (b): the forms of a certificate have `((1 + m) ^ δ² β) ^ C` bits. -/
theorem Small.certificate {𝒲 : ∀ i, Finset (U i).lat.Saturated} {η : Γ.ι → ℝ} (hk : PolyU Γ fun i => 2 ^ k i)
    (hι : PolyEnum Γ fun i => Fin (δ i)) (hU : Poly Γ U) (hm : Poly Γ m) (hb : PBd Γ fun i => (1 + m i) ^ δ i ^ 2) :
    Small Γ (fun i => ∀ g : Inner (δ i), Matrix (SST (m i • ω (δ i) g.1)) (SST (m i • ω (δ i) g.1)) (EN (k i)))
      fun i φ => Certificate (U i).lat (𝒲 i) (η i) (m i) φ := by
  refine .of_sub_of_imp (R := fun i => 2 ≤ δ i ∧ 1 ≤ m i) (fun i φ h => ⟨h.two_le, h.one_le⟩) ?_
  obtain ⟨n, hn, e⟩ := exists_deg_le hk hι hU
  let Γ' := Γ.sub fun i => 2 ≤ δ i ∧ 1 ≤ m i
  let Δ := Γ'.all fun p => Inner (δ p.1)
  have exponent : PBd Δ fun p => m p.1.1 := hb.weakenSub.weaken.of_le fun p =>
    (Nat.le_add_left ..).trans (Nat.le_self_pow (by have := p.1.2.1; positivity) _)
  have shape : Flags Δ fun p => m p.1.1 • ω (δ p.1.1) p.2.1.1 :=
    .ofShape (hm.weakenSub.weaken.shape_smul (.shape_ω hι.un.weaken⁺ Poly.var.val.fin_val)) <|
      hb.weakenSub.weaken.of_le fun p =>
        work_le_pow ((cols_smul ..).trans_le (mul_le_of_le_one_right' (cols_ω_le _))) p.1.2.2
  have hL := shape.weyl hk.weaken⁺ hU.weaken⁺
  exact (Small.lam (Γ := Γ')
    (P := fun p (g : Inner _) F => ((U p.1).weyl (m p.1 • ω (δ p.1) g.1)).lat.HasIntegralValues F ∧
    ∀ v : Place _, NormLe (((U p.1).weyl (m p.1 • ω (δ p.1) g.1)).T.map v) (F.map v) (2 ^ (4 * m p.1 * (n p.1 + 1))))
    hι.inner.weakenSub (Small.form hk.weaken⁺ shape.enum hL
      (((PBd.const 4).mul exponent).mul (hn.add (.const 1)).weaken⁺))).mono
    fun p φ h => h.bounds (e p.1)

/-- A lattice with the data of a certificate. -/
private structure CertInput where
  k : ℕ
  δ : ℕ
  U : LatData (EN k) (Fin δ)
  two_le : 2 ≤ δ
  𝒲 : Finset U.lat.Saturated
  η : ℝ
  m : ℕ

/-- Proof of Proposition 24.1 (b), in closed form: a certificate is given by its exponent and the matrices of its
forms. -/
theorem verifier_size : ∃ᵈ C : ℕ, ∀ (k δ : ℕ) (U : LatData (EN k) (Fin δ)), 2 ≤ δ →
    ∀ 𝒲 η m φ, Certificate U.lat 𝒲 η m φ → leafCount (m, φ) ≤ ((1 + m) ^ δ ^ 2 * leafCount U) ^ C := by
  let Γ : Ctx := ⟨CertInput, fun x => enc (x.U, x.m), fun x => (1 + x.m) ^ x.δ ^ 2 * leafCount x.U⟩
  have two (x : CertInput) : 2 ≤ Γ.sz x := le_trans (show 1 + 1 ≤ leafCount x.U.ideal + leafCount x.U.T from
    add_le_add (BinaryTree.size_pos _) (BinaryTree.size_pos _)) (Nat.le_mul_of_pos_left _ (by positivity))
  have hU : Poly Γ fun x => x.U := ⟨Computes.inp.hd, PBd.sz.of_le fun _ => Nat.le_mul_of_pos_left _ (by positivity)⟩
  have hb : PBd Γ fun x => (1 + x.m) ^ x.δ ^ 2 :=
    PBd.sz.of_le fun _ => Nat.le_mul_of_pos_right _ (BinaryTree.size_pos _)
  have exponent (x : CertInput) : x.m ≤ 2 ^ (1 + x.m) ^ x.δ ^ 2 := ((Nat.le_add_left ..).trans
    (Nat.le_self_pow (by have := x.two_le; positivity) _)).trans Nat.lt_two_pow_self.le
  obtain ⟨_, digits, short⟩ := Small.nat_le_two_pow hb
  have hm : Poly Γ fun x => x.m := ⟨Computes.inp.tl, digits.of_le fun x => short x _ (exponent x)⟩
  have hk := hU.lat_degree fun x => two_pos.trans_le x.two_le
  have hι := (LatData.poly_T hU).enum_of_matrix
  obtain ⟨K, hK, le⟩ := hm.small.prod (Small.certificate (𝒲 := CertInput.𝒲) (η := CertInput.η) hk hι hU hm hb)
  obtain ⟨C, hC⟩ := hK.exists_le_pow two
  exact ⟨C, fun k δ U hδ 𝒲 η m φ h => (le ⟨k, δ, U, hδ, 𝒲, η, m⟩ _ ⟨rfl, h⟩).trans (hC _)⟩

end QL
