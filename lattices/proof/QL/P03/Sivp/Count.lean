/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Built.Universal.Composition.Sockets
import QL.P03.OneConstant
import QL.P03.Quick
import QL.P03.Composition.NearLinear
public import QL.P03.Sivp.Ends
import QL.Quantum.Built.Universal.Composition.Pair
import QL.Quantum.Built.Universal.Composition.Unit
import QL.Close.Short.FP
import QL.Run.Long.Rules.Shared
import QL.Prob.Test.Solvers
import QL.P02.Iterate.Checker
public import QL.Quantum.Texts.Close.Near
import QL.P03.Peel.Peeling
import QL.Quantum.Built.Universal.Composition.Calls
import QL.Num.Logs.Basic

/-! # Paper 3, Lemma 18.8: the unitary implementation of the algorithm of Theorem B -/

public section

namespace QL.P03

open QL.Common Real

variable {G : Type} [Gates G]

/-! ## The output register of the given circuit -/

private theorem finds_mono {I S : Type} {𝒪 𝒪' : RandomFunction I fun _ => S} (h : ∀ x s, 𝒪 x (some s) ≤ 𝒪' x (some s))
    (σ : PMF S) (ν : S → PMF I) : 𝒪.finds σ ν ≤ 𝒪'.finds σ ν := by
  refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) ?_
  simp only [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
  refine ENNReal.tsum_le_tsum fun s => mul_le_mul_right (ENNReal.tsum_le_tsum fun x => mul_le_mul_right ?_ _) _
  change (𝒪 x).toOuterMeasure {some s} ≤ (𝒪' x).toOuterMeasure {some s}
  simpa only [PMF.toOuterMeasure_apply_singleton] using h x s

/-- A circuit without output qubits rejects nothing and accepts nothing. -/
private theorem test_eq_none [Gates.Matrices G] {I : Type} [Enc I] {V : QuantumCircuit G} (e : V.outputQubits = 0) :
    (V.decider : RandomFunction I _) = fun _ => .pure none := by
  funext x
  obtain ⟨_, _, _, _⟩ := V
  subst e
  unfold QuantumCircuit.decider QuantumCircuit.asOracle
  split
  exacts [PMF.map_const .., rfl]

namespace LweArgs

/-- More than the number of bits of a secret. -/
@[expose] def outs (a : LweArgs) : ℕ := 2 * (3 * (a.k * a.k) + 1 + a.k * (3 * leafCount a.q + 2))

private theorem size_lt_outs {a : LweArgs} [NeZero a.q] (s : Fin a.k → ZMod a.q) : bitSize s < a.outs := by
  have entries := leafCount_vector_le fun j => leafCount_zmod_le (s j)
  have length := length_bitsOf s
  unfold bitSize outs
  omega

/-- The output register may be cut off after `a.outs` qubits. -/
theorem Broken.resize [Gates.Matrices G] [Gates.Lawful G] [Spelling G] {E : HEnv} [Spelling.Sound G E] [HMode] [Phase]
    [Hosts G] {a : LweArgs} {V : QuantumCircuit G} (h : a.Broken V) (ha : a.Valid) :
    a.Broken (V.resize V.inputQubits a.outs) := by
  obtain ⟨_, wf, h⟩ := h
  obtain ⟨-, -, -, -, -, δ_pos, -⟩ := ha
  refine ⟨‹_›, wf.resize .., ?_⟩
  cases e : a.solver <;> simp only [e, Bool.cond_true, Bool.cond_false] at h ⊢
  · have outputs : 0 < V.outputQubits := Nat.pos_of_ne_zero fun empty => by
      simp [test_eq_none empty, RandomFunction.signedAdvantage, RandomFunction.accepts, PMF.bind_const,
        δ_pos.not_ge] at h
    have same : ((V.resize V.inputQubits a.outs).decider : RandomFunction
        (P02.Query a.k a.m a.q a.p) _) =
        V.decider := by
      funext x
      by_cases hx : bitSize x ≤ V.inputQubits
      · exact QuantumCircuit.test_resize wf hx hx outputs (by unfold outs; omega)
      · exact (ite_eq_right hx).trans (ite_eq_right hx).symm
    rwa [same]
  · refine h.trans (finds_mono (fun x s => ?_) ..)
    by_cases hx : bitSize x ≤ V.inputQubits
    · exact le_orc_resize wf hx (size_lt_outs s)
    · rw [orc_eq_zero (.inl (not_le.1 hx))]
      exact zero_le

end LweArgs

private theorem renumbers_resize (V : QuantumCircuit G) (o : ℕ) : Renumbers (V.resize V.inputQubits o) V := by
  refine ⟨rfl, ⟨_, QuantumCircuit.move_injective⟩, fun q => ?_, rfl⟩
  simp only [Function.Embedding.coeFn_mk, QuantumCircuit.move, QuantumCircuit.moved]
  split_ifs <;> omega

/-! ## The algorithm with the subroutines `𝒯` and `𝒰` -/

open HUnit in
/-- An algorithm whose subroutine is `𝒯` calls the first subroutine. -/
private theorem lifts_first [mode : HMode] [Phase] [Among] (single : ¬mode.two) {Γ : Ctx} {x y a o : Γ.ι → ℕ}
    (hx : PolyU Γ x) (hy : PolyU Γ y) (ha : PolyU Γ a) (ho : PolyU Γ o) {T}
    (alike : ∀ i γ β, T i γ β → ((callFirst (x i) (y i) (a i) (o i)).box (mode := mode.both) wf_callFirst γ).Alike
      β.alone) :
    ServedBy mode mode.both Γ (x := x) (y := y) (fun i 𝓑 =>
      ((callFirst (x i) (y i) (a i) (o i)).box (mode := mode.both) wf_callFirst (𝓑.box _ _)).stepOf) T := by
  intro Δ φ le c γ _ P G R h
  have both := h.toBoth
  let _ := mode.both
  have first := (HUnits.stepping (.hunit_callFirst hx hy ha ho) (.cost_callFirst hx hy ha ho) (fun _ => wf_callFirst)
    fun _ => calls_callFirst.le).le le
  refine (((both.fill first).calls fun _ => (mul_one _).le).imp
    (fun j _ _ good β env serves => good.2 single β env (alike _ _ β serves)) fun _ _ _ => trivial).text ?_
  rintro _ _ _ - ⟨_, _, _, ⟨⟩, printed⟩
  exact printed

/-! ## The units -/

variable {i : ℕ} {ξ : ℝ}

/-- In small ranks the subroutines are not called; their parameters are those of some large rank. -/
private def LweAt.raise (z : LweAt) : LweAt := if nLv ≤ z.n then z else ⟨{ z.a with k := nLv + 1, q := 2 }, nLv⟩

private theorem large_raise {z : LweAt} (h : TestRange ξ z.a z.n) :
    LvRange LweArgs.Pow z.raise.a z.raise.n := by
  unfold LweAt.raise
  split_ifs with large
  · exact ⟨h.valid, large, h.mem⟩
  · obtain ⟨-, hm, -, rest⟩ := h.valid
    exact ⟨⟨Nat.le_add_left .., hm, le_rfl, rest⟩, le_rfl, by
      simp [LweArgs.Pow, LweArgs.lq, show Nat.log 2 2 = 1 from Nat.log_pow one_lt_two 1]⟩

private theorem poly_raise {Γ : Ctx} {z : Γ.ι → LweAt} (hz : Poly Γ z) : Poly Γ fun j => (z j).raise := by
  have ha := LweAt.poly_a hz
  exact ((Poly.const nLv).nat_le (LweAt.polyU_n hz).toPoly).ite' hz (poly_at_mk (.un_const _) (poly_at_m hz) (.const _)
    (poly_at_p hz) (LweArgs.poly_α ha) (LweArgs.poly_δ ha) (poly_at_inv hz) (LweArgs.poly_solver ha) (.un_const _))

private theorem count_raise {z : LweAt} (h : TestRange ξ z.a z.n) (e : ℕ) :
    z.raise.a.count z.raise.n e ≤ z.a.count z.n (11 * e) := by
  have base := h.valid.two_le_base h.two_le
  unfold LweArgs.count
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ e
  unfold LweAt.raise
  split_ifs
  · exact Nat.le_self_pow (by decide) _
  · logs [nLv, h.two_le]

/-- The exponent in the number of copies of a distinguisher. -/
private abbrev eTest (i : ℕ) : ℕ := cRuns i + 12 * eLv + 2

/-- The parameters in the range for a distinguisher, and the bound for the length of the input. -/
private abbrev TestPar (ξ : ℝ) : Type := Dom (TestRange ξ) × UnaryNumber

/-- The parameters of LWE and the rank. -/
private abbrev TestPar.z (w : Par (TestPar ξ)) : LweAt := w.1.1.1

/-- The bound for the length of the input. -/
private abbrev TestPar.b (w : Par (TestPar ξ)) : ℕ := w.1.2.n

private theorem TestPar.range (w : Par (TestPar ξ)) : TestRange ξ (z w).a (z w).n := w.1.1.2

/-- The number of copies, if `𝒰` contains `c` of them. -/
private theorem copies_two_le {N c : ℕ} (base : 2 ≤ N) (hc : c ≤ N ^ (11 * eLv)) :
    2 * N ^ (cRuns i + eLv) * (1 + c) ≤ N ^ eTest i :=
  have := Nat.one_le_pow (11 * eLv) N (by omega)
  calc 2 * N ^ (cRuns i + eLv) * (1 + c) ≤ 2 * N ^ (cRuns i + eLv) * (2 * N ^ (11 * eLv)) := by
        gcongr
        omega
    _ = 2 ^ 2 * N ^ (cRuns i + 12 * eLv) := by ring
    _ ≤ N ^ 2 * N ^ (cRuns i + 12 * eLv) := by gcongr
    _ = _ := by ring

section
open TestPar HUnit
variable [mode : HMode] [Phase] [Among] [Circuits] [Circuits.Built] [HSlot.Listed] [tests : Fact HMode.allow]
  (hξ : 1 ≤ ξ ∧ ξ ≤ xi i)
include hξ

/-- The algorithm of Theorem B for a box `γ` with two subroutines: Theorem A calls the first one, `β`, and the
procedure of Corollary 2.7 the second one, `δ`, which implements the decoding algorithm for the inputs of at most `s`
bits. -/
private theorem does_two {L : powCover.Laws LweArgs.Pow} (h : L.Good) {Γ : Ctx} {w : Γ.ι → Par (TestPar ξ)}
    (hw : Γ.Le (ParCtx _) w) {B : ∀ j, RatMatrix (z (w j)).n (z (w j)).n} (hB : Poly Γ B)
    (basis : ∀ j, HasIndependentColumns (B j)) {s M : Γ.ι → ℕ} (hs : PolyU Γ s) (hM : PolyU Γ M)
    (short : ∀ j, (z (w j)).Short floorPow i (s j))
    (wide : ∀ j range, DecPar.Wide ⟨((z (w j), (w j).2), ⟨s j⟩), range⟩ (M j)) :
    let first j := (callFirst (w j).2.1.n (w j).2.2.n (s j + M j) (M j)).box (mode := mode.both) wf_callFirst
    let second j := (callSecond (w j).2.1.n (w j).2.2.n (s j + M j) (M j)).box (mode := mode.both)
      (wf_callSecond tests.out)
    HDoes (mode := mode.both) Γ (fun j => (w j).2.1.n + (s j + M j)) (fun j => (w j).2.2.n + M j) (fun _ => 1)
      (fun j => (z (w j)).a.count (z (w j)).n (cRuns i + eLv))
      (fun j 𝓑 _ _ _ => @exactBelow _ sivpMethods nLv (B j) (@LweArgs.byDecoder _ _ sivpMethods cLv i (z (w j)).a
        (z (w j)).n (s j) (fun q => LvIn.w ((z (w j), (w j).2), q)) _ _ (second j (𝓑.box _ _)).stepOf (B j)) _ _
        (first j (𝓑.box _ _)).stepOf)
      (fun j γ μ => (∃ β δ, (first j γ).Alike β.alone ∧ (second j γ).Alike δ ∧ Among.ok β.env ∧ (z (w j)).a.Tells β ∧
          ∀ range, DecPar.Decodes L ⟨((z (w j), (w j).2), ⟨s j⟩), range⟩ β δ) → 1 - 2⁻¹ ^ (z (w j)).n ≤
        (SIVP _ (cSivp * √((z (w j)).n * (z (w j)).a.g (z (w j)).n * (z (w j)).a.g' (z (w j)).n))).wins (B j) μ)
      tolerance := by
  intro first second
  let Δ := Γ.sub fun j => ¬(z (w j)).n < nLv
  have large (j : Δ.ι) := (range (w j.1)).lv (not_lt.1 j.2)
  let par (j : Δ.ι) : DecPar LweArgs.Pow := ⟨((z (w j.1), (w j.1).2), ⟨s j.1⟩), large j⟩
  have hz : Poly Γ fun j => z (w j) := hw.param.fst.val
  have hpar : Poly Δ par := (((hz.mk (hw.ins.mk hw.outs)).mk hs).weakenSub).of_enc fun _ => rfl
  have ins := Poly.un_add hs hM
  have lift := lifts_first HSlot.Listed.single (Γ := Δ) hw.ins.weakenSub hw.outs.weakenSub ins.weakenSub hM.weakenSub
    (T := fun j γ β => (first j.1 γ).Alike β.alone ∧ ∃ δ, (second j.1 γ).Alike δ ∧ (par j).Decodes L β δ)
    fun _ _ _ => And.left
  have sample := (Cover.sampling (c := powCover) (dom := LweArgs.Pow)).toBoth
  have spare (j : Δ.ι) {x y} {β : HBox x y} := levels_pow.exists_wins (β := β) (large j)
  have allow := tests.out
  let _ := mode.both
  have call := HUnits.stepping (.hunit_callSecond hw.ins hw.outs ins hM) (.cost_callSecond hw.ins hw.outs ins hM)
    (fun _ => wf_callSecond (mode := mode) allow) fun _ => calls_callSecond.le
  have decoder := (call.le (Δ := Δ) Ctx.Le.refl.sub).mono (Γ := Δ) (Post' := fun j γ δ' => ∀ β, Among.ok β.env →
      ((first j.1 γ).Alike β.alone ∧ ∃ δ, (second j.1 γ).Alike δ ∧ (par j).Decodes L β δ) → (par j).Decodes L β δ')
    (by rintro j γ _ - rfl β - ⟨-, δ, alike, decodes⟩ x takes hx y; exact alike.law _ ▸ decodes x takes hx y)
  have runs := runs_written h (sample.imp fun _ _ _ => And.left) hpar (fun j => wide j.1 _) lift decoder fun j =>
    Nat.mul_pos two_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (by decide)
      (pow_pos (two_pos.trans_le ((range _).valid.two_le_base (range _).two_le)) _)))
  have sivp := Runs.sivp hz.weakenSub hB.weakenSub (basis ·.1) hξ poly_floorPow (fun _ => range _) hs.bd.weakenSub
    (short ·.1) runs fun j _ _ ⟨_, _, env, tells⟩ => spare j env tells
  let P j (𝓑 : Plug) : Printed _ := fun _ _ _ => @LweArgs.byDecoder _ _ sivpMethods cLv i (z (w j)).a (z (w j)).n (s j)
    (fun q => LvIn.w ((z (w j), (w j).2), q)) _ _ (second j (𝓑.box _ _)).stepOf (B j) _ _ (first j (𝓑.box _ _)).stepOf
  refine .text (does_exactBelow hz hB basis (P := P) ?factor (.text (sivp.imp ?wins) ?levels)) ?cases
  case factor => exact fun _ => (range _).valid.one_le_factor (range _).two_le
  case wins =>
    exact fun _ _ _ wins ⟨β, δ, one, two, env, tells, decodes⟩ => wins ⟨β, ⟨one, δ, two, decodes _⟩, env, tells⟩
  case levels => exact fun _ _ _ _ => sivpByLevels_at
  intro j _ _ _ printed
  unfold exactBelow at printed ⊢
  split_ifs at printed ⊢ <;> exact printed

/-- Lemma 18.8 for a distinguisher: the variant of Fact 2.2 is applied to the decoding algorithm, which gives `𝒰`, and
to the whole algorithm with the subroutines `𝒯` and `𝒰`. -/
private theorem exists_testUnits : ToBox (ι := TestPar ξ) (fun w β => (z w).a.Tells β)
      (fun w => SureSolver (z w).n (cSivp * √((z w).n * (z w).a.g (z w).n * (z w).a.g' (z w).n)) (b w))
      (fun w => w.1.1.a.count w.1.1.n (eTest i)) (·.2.n)
      fun w => @LweArgs.countTest _ _ sivpMethods nLv cLv i w.1.1.a w.1.1.n w.2.n := by
  obtain ⟨L, h⟩ := good_powCover.exists_laws
  obtain ⟨M, U, hM, wide, -, one⟩ := exists_oneDecoder h
  let Γ := ParCtx (TestPar ξ)
  have hz : Poly Γ z := par_fst.fst.val
  obtain ⟨s, hs, short⟩ := exists_short hξ (δ := Dom (TestRange ξ)) Poly.self.val (·.2)
  let par (w : Γ.ι) : DecPar LweArgs.Pow := ⟨(((z w).raise, w.2), ⟨s w.1.1⟩), large_raise (range w)⟩
  have unraise (w : Γ.ι) (large : LvRange LweArgs.Pow (z w).a (z w).n)
      (Φ : ∀ z : LweAt, LvRange LweArgs.Pow z.a z.n → Prop) (raised : Φ _ (large_raise (range w))) : Φ (z w) large := by
    simpa only [show (z w).raise = z w from ite_eq_left large.large] using raised
  have bits := hs.le (Δ := Γ) (.call par_fst.fst)
  have hpar : Poly Γ par := (((poly_raise hz).mk (par_ins.mk par_outs)).mk bits).of_enc fun _ => rfl
  have width := hM.le (.call hpar)
  let P (w : Γ.ι) (B : RatMatrix (z w).n (z w).n) : Prop := HasIndependentColumns B ∧ bitSize B ≤ b w
  obtain ⟨t, fast, -, follows, -, goal⟩ := does_two hξ h (Γ := Γ.ext _ P) Ctx.Le.refl.ext .var (·.2.2.1) bits.weaken
    width.weaken (short ·.1.1.1) fun j large => unraise j.1 large
      (fun z h => DecPar.Wide ⟨((z, j.1.2), ⟨s j.1.1.1⟩), h⟩ (M (par j.1))) (wide _)
  obtain ⟨m, T, hm, hT, ⟨_, factor, cost⟩, unit⟩ :=
    HFast.implement_two (Γ := Γ) (P := P) (O := fun w _ => Family (z w).n) fast ok_par par_ins par_outs
    (poly_at_count hz _) par_fst.snd (fun _ _ hB => hB.2) (one.poly.le (.call hpar))
    (Poly.un_add bits width) width (fun w => one.wf (par w)) tests.out
  choose wf calls law tied using unit
  have size := (factor.mul ((PBd.const 1).add (one.cost.le (Ctx.Le.call hpar)))).of_le cost
  refine ⟨m, T, par_fst.snd, hm, hT, size, poly_at_count Poly.self.fst.val _, wf, fun w => (calls w).trans ?_,
    fun w β env hβ => ⟨HUnit.plain_box _ hβ.1, fun B hB fit => ?_⟩, fun w 𝓑 ready => ?_⟩
  · have raised := ((par w).2.lv.calls_le (n := 0) zero_le).trans (count_raise (range w) eLv)
    have within_levels := (Nat.mul_le_mul_right _ (by decide : 2 ≤ nZero)).trans ((Nat.le_add_right ..).trans raised)
    exact copies_two_le ((range w).valid.two_le_base (range w).two_le) ((one.calls _).trans within_levels)
  · have implemented := law w (wf w) β B ⟨hB, fit⟩
    have first := alike_callFirst (one.wf (par w)) hβ.1
    have second := alike_callSecond tests.out (one.wf (par w)) hβ.1
    have decodes large := unraise w large
      (fun z h => DecPar.Decodes L ⟨((z, w.2), ⟨s w.1.1⟩), h⟩ β ((U (par w)).box (one.wf _) β)) (one.post (par w) β env)
    let _ := mode.both
    exact goal ⟨w, B, hB, fit⟩ _ env _ implemented.within ⟨β, _, first, second, env, hβ, decodes⟩
  obtain ⟨𝓤, _, carries, built⟩ := one.builds (par w) 𝓑 ready
  let text := @LweArgs.countText _ _ sivpMethods nLv cLv i (z w).a (z w).n (s w.1.1)
    (fun q => LvIn.w ((z w, w.2), q)) w.2.1.n w.2.2.n (M (par w)) (M (par w))
  refine (tied w text 𝓑 ready.any 𝓤 _ carries ?_).imp fun _ => .imp fun _ h =>
    ⟨h.1, _, _, _, _, 𝓤, fun large => ?_, le_rfl, h.2⟩
  · rintro B hB _ ⟨γ, _, _, rfl, first, second, plain, env⟩
    obtain ⟨_, _, printed, serves⟩ := follows ⟨w, B, hB⟩ _ (Plug.ready_single plain (env ▸ ready.good.env))
    have joins := Universal.joins_sock tests.out first second
    let _ := mode.both
    exact env ▸ serves.spellsAt first second ⟨_, _, joins, by simpa only [Plug.box_single] using printed⟩
  · exact unraise w ((range w).lv large)
      (fun z _ => z.a.OneDecoder z.n (s w.1.1) (fun q => LvIn.w ((z, w.2), q)) (𝓑.socket ..) 𝓤) built

end

/-- The parameters in the range of Theorem B and the bound `b` for the length of the input. -/
structure CountPar (ξ : ℝ) : Type where
  z : LweAt
  b : ℕ
  range : z.a.InRange ξ cB z.n

@[fields] instance : Enc (CountPar ξ) := ⟨fun w => enc (w.z, UnaryNumber.mk w.b)⟩

/-- The exponent in the number of copies. -/
@[expose] def eCount (i : ℕ) : ℕ := 20 * (cRuns i + 12 * eLv + 2)

/-- The units `U w` implement the algorithm of Theorem B for inputs of size at most `b`. -/
abbrev CountUnits [HMode] [Phase] [Among] [Circuits] (ξ : ℝ) (i : ℕ) (o' : Par (CountPar ξ) → ℕ)
    (U : ∀ w, HUnit w.1.b (o' w)) : Prop :=
  Units (fun w β => w.1.z.a.By β) (fun w => SureSolver w.1.z.n (w.1.z.a.factor cB w.1.z.n) w.1.b)
    (fun w => w.z.a.count w.z.n (eCount i)) (·.1.b) o'
    (fun w => @LweArgs.counted _ _ sivpMethods nLv cLv i w.z.a w.z.n w.b) U

section
variable [HMode] [Phase] [Among] [Circuits] [Circuits.Built] [HSlot.Listed] [Fact HMode.allow]
  (hξ : 1 ≤ ξ ∧ ξ ≤ xi i)
include hξ

/-- The implementation for a distinguisher with the parameters `args`. -/
private theorem toBox_akin {ι : Type} [Enc ι] {c : ι → CountPar ξ} (hc : Poly (.of ι) c) {args : ι → LweArgs}
    (akin : ∀ w, Akin (c w).z.a (args w) (c w).z.n) (hargs : Poly (.of ι) fun w => LweAt.mk (args w) (c w).z.n)
    (le : ∀ w, (args w).count (c w).z.n (eTest i) ≤ (c w).z.a.count (c w).z.n (eCount i)) :
    ToBox (fun w β => (args w.1).Tells β)
      (fun w => SureSolver (c w.1).z.n ((c w.1).z.a.factor cB (c w.1).z.n) (c w.1).b)
      (fun w => (c w).z.a.count (c w).z.n (eCount i)) (fun w => (c w).b)
      fun w => @LweArgs.countTest _ _ sivpMethods nLv cLv i (args w) (c w).z.n (c w).b :=
  have two : 1 ≤ ξ ∧ ξ ≤ 2 := ⟨hξ.1, hξ.2.trans (xi_spec.1 i).2.le⟩
  have units := (exists_testUnits hξ).comp (φ := fun w : ι =>
    (⟨⟨args w, (c w).z.n⟩, (akin w).sivpRange two (c w).range⟩, ⟨(c w).b⟩)) (hargs.mk (CountPar.polyU_b hc))
  units.mono (fun _ _ => id) (fun w _ post => post.mono (akin w.1).factor_le)
    (poly_at_count (CountPar.poly_z hc) _) le

/-- P03 Lemma 18.8, second claim, as units. «For a solver let `𝒯` be the unitary implementation of the distinguisher of
Lemma 3.3, which contains one copy of `𝒱`». -/
theorem exists_countUnits : ∃ o' U, CountUnits ξ i o' U := by
  have hz : Poly (.of (CountPar ξ)) (·.z) := CountPar.poly_z .self
  have valid (w : CountPar ξ) : w.z.a.Valid := w.range.1
  have two_le (w : CountPar ξ) : 2 ≤ w.z.n := w.range.2.1
  have fromTest := toBox_akin hξ .self (fun w => (valid w).akin_self (two_le w)) hz fun w =>
    Nat.pow_le_pow_right (one_le_two.trans ((valid w).two_le_base (two_le w))) (by unfold eTest eCount; omega)
  let numbers (w : CountPar ξ) := w.z.a.tester
  have kept : Poly (.of (Recorded numbers)) (·.1.1) := Poly.self.le Recorded.le
  have held := poly_tester_of (CountPar.poly_z kept) (fun p => valid p.1.1) Recorded.read
  obtain ⟨_, _, tester⟩ := exists_units_tester (CountPar.poly_z kept) (fun p => valid p.1.1) held
  have onRecord := (toBox_akin hξ kept (fun p => (valid p.1.1).akin_tester (two_le _)) held
    fun p => (valid p.1.1).count_tester (two_le _)).fillUnits tester fun _ _ _ _ => SureSolver.emb
  have fromSolver := onRecord.comp (φ := fun w => ⟨(w, numbers w), rfl⟩)
    ((Poly.self.mk (poly_testerArgs hz valid)).of_enc fun _ => rfl)
  exact (fromSolver.mono (fun _ _ => id) (fun _ _ => id) (poly_at_count hz _) fun _ => (mul_one _).le).ite fromTest
    (LweArgs.poly_solver (LweAt.poly_a hz)) (CountPar.polyU_b .self)

end

/-! ## The situations of Lemma 18.8 -/

variable (G) in
/-- The parameters, the rank, the bound `b` and the given circuit. -/
structure CountCase [Gates.Matrices G] (ξ : ℝ) : Type where
  a : LweArgs
  n : ℕ
  b : ℕ
  V : QuantumCircuit G
  range : a.InRange ξ cB n
  broken : a.Broken V

namespace CountCase

variable [Gates.Matrices G] (z : CountCase G ξ)

/-- The parameters of the unit. -/
private abbrev par : Par (CountPar ξ) := (⟨⟨z.a, z.n⟩, z.b, z.range⟩, ⟨z.V.inputQubits⟩, ⟨z.a.outs⟩)

/-- The given circuit with an output register of the length of a secret. -/
private abbrev cut : QuantumCircuit G := z.V.resize z.V.inputQubits z.a.outs

/-- The input from which the template is computed. -/
private abbrev short := (z.a, unary (z.a.scale z.n), z.n, unary z.b, unary z.V.inputQubits)

/-- The input from which the circuit is computed. -/
private abbrev input := (z.a, z.n, unary z.b, z.V)

/-- `b^C · poly` -/
private abbrev bound (C : ℕ) : ℕ := z.b ^ C * (z.a.scale z.n + bitSize (z.a.α, z.a.δ) + z.V.inputQubits) ^ C

private theorem broken_cut [Gates.Lawful G] [Spelling G] {E : HEnv} [Spelling.Sound G E] [HMode] [Phase] [Hosts G] :
    z.a.Broken z.cut := z.broken.resize z.range.1

private theorem leafCount_par :
    leafCount z.par = z.a.k + z.a.p + z.a.m + ⌈1 / z.a.δ⌉₊ + z.n + leafCount z.a + z.b + z.V.inputQubits +
    z.a.outs + 8 := by
  change leafCount (UnaryNumber.mk z.a.k) +
    (leafCount (UnaryNumber.mk z.a.p) + (leafCount (UnaryNumber.mk z.a.m) + (leafCount (UnaryNumber.mk ⌈1 / z.a.δ⌉₊) +
    (leafCount (UnaryNumber.mk z.n) + leafCount z.a)))) + leafCount (UnaryNumber.mk z.b) +
      (leafCount (UnaryNumber.mk z.V.inputQubits) + leafCount (UnaryNumber.mk z.a.outs)) = _
  simp only [leafCount, enc_un, BinaryTree.size_ofUnary]
  omega

private theorem leafCount_short_le : leafCount z.short + 2 ≤ (leafCount z.par + 2) ^ 2 := by
  have rank : leafCount z.n ≤ 2 * z.n + 1 := leafCount_nat_le_of_lt z.n.lt_two_pow_self
  have short :
      leafCount z.short = leafCount z.a + (z.a.scale z.n + 1) + leafCount z.n + (z.b + 1) + (z.V.inputQubits + 1) := by
    simp only [short, leafCount, enc_mk, enc_unary, enc_un, BinaryTree.size_cons, BinaryTree.size_ofUnary]
    omega
  have par := z.leafCount_par
  calc leafCount z.short + 2 ≤ 3 * (leafCount z.par + 2) := by unfold LweArgs.scale at short; omega
    _ ≤ (leafCount z.par + 2) * (leafCount z.par + 2) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := (sq _).symm

private theorem leafCount_par_le (hb : 1 ≤ z.b) : leafCount z.par + 2 ≤ z.bound 6 := by
  obtain ⟨valid, two_le, -⟩ := z.range
  obtain ⟨hk, hm, hq, hp⟩ := z.broken.le valid
  have nat (k : ℕ) : leafCount k ≤ 2 * k + 1 := leafCount_nat_le_of_lt k.lt_two_pow_self
  have args : leafCount z.a ≤ 2 * (z.a.k + z.a.m + z.a.q.size + z.a.p) + bitSize (z.a.α, z.a.δ) + 7 := by
    have rates : leafCount z.a.α + leafCount z.a.δ ≤ bitSize (z.a.α, z.a.δ) := leafCount_le_length_bitsOf (z.a.α, z.a.δ)
    change leafCount z.a.k +
      (leafCount z.a.m + (leafCount z.a.q + (leafCount z.a.p + (leafCount z.a.α + (leafCount z.a.δ +
      leafCount z.a.solver))))) ≤ _
    linarith [nat z.a.k, nat z.a.m, nat z.a.p, leafCount_nat_le z.a.q, leafCount_bool_le z.a.solver]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = z.b * (z.a.scale z.n + bitSize (z.a.α, z.a.δ) + z.V.inputQubits) := ⟨_, rfl⟩
  have sum_le : z.n + z.a.m + ⌈1 / z.a.δ⌉₊ + bitSize (z.a.α, z.a.δ) + z.V.inputQubits ≤ Y :=
    hY ▸ Nat.le_mul_of_pos_left _ hb
  have four_le : 4 ≤ Y := by
    have := valid.one_le_ceil
    have := valid.2.1
    omega
  have b_le : z.b ≤ Y := hY ▸ Nat.le_mul_of_pos_right _ (by unfold LweArgs.scale; omega)
  have outs_le : z.a.outs ≤ 2 * (3 * (Y * Y) + 1 + Y * (7 * Y)) := by
    have modulus := leafCount_nat_le z.a.q
    unfold LweArgs.outs
    gcongr <;> omega
  have le_sq : 4 * Y ≤ Y * Y := Nat.mul_le_mul_right _ four_le
  rw [mul_left_comm Y] at outs_le
  calc leafCount z.par + 2 ≤ 4 ^ 4 * (Y * Y) := by rw [leafCount_par]; omega
    _ ≤ Y ^ 4 * (Y * Y) := by gcongr
    _ = z.bound 6 := by rw [bound, ← mul_pow, ← hY]; ring

private theorem bound_mono (hb : 1 ≤ z.b) {C C' : ℕ} (le : C ≤ C') : z.bound C ≤ z.bound C' := by
  obtain ⟨-, two_le, -⟩ := z.range
  unfold bound
  gcongr
  unfold LweArgs.scale
  omega

private theorem pow_leafCount_par_le (hb : 1 ≤ z.b) {d C : ℕ} (hC : 6 * d ≤ C) :
    (leafCount z.par + 2) ^ d ≤ z.bound C :=
  calc (leafCount z.par + 2) ^ d ≤ z.bound 6 ^ d := Nat.pow_le_pow_left (z.leafCount_par_le hb) d
    _ = z.bound (6 * d) := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ z.bound C := z.bound_mono hb hC

private theorem polyU_inputs : PolyU (.given short) fun z : CountCase G ξ => z.V.inputQubits :=
  PolyU.of_unary (Poly.given (x := short)).snd.snd.snd.snd

private theorem polyU_outs : PolyU (.given short) fun z : CountCase G ξ => z.a.outs := by
  have args : Poly (.given short) fun z : CountCase G ξ => (z.a.k, z.a.m, z.a.q, z.a.p, z.a.α, z.a.δ, z.a.solver) :=
    (Poly.given (x := short)).fst
  have hk : PolyU (.given short) fun z : CountCase G ξ => z.a.k :=
    .of_bd args.fst (polyU_inputs.bd.of_le fun z => (z.broken.le z.range.1).1)
  poly [LweArgs.outs, args.snd.snd.fst.un_leafCount]

private theorem le_par : (Ctx.given short).Le (ParCtx _) (par (G := G) (ξ := ξ)) := by
  have given := Poly.given (x := short (G := G) (ξ := ξ))
  have told : PBd (.given short) fun z : CountCase G ξ => z.a.scale z.n :=
    given.snd.fst.un_length.bd.of_le fun _ => List.length_replicate.ge
  have hn : PolyU (.given short) fun z : CountCase G ξ => z.n :=
    .of_bd given.snd.snd.fst (told.of_le fun z => by unfold LweArgs.scale; omega)
  have hb : PolyU (.given short) fun z : CountCase G ξ => z.b := PolyU.of_unary given.snd.snd.snd.fst
  have hz := poly_at_of given.fst hn told polyU_inputs.bd fun z => z.broken.le z.range.1
  exact P03.le_par (CountPar.poly_of hz hb) polyU_inputs polyU_outs

end CountCase

/-! ## The bounds -/

variable [Enc G]

section
variable [Gates.Matrices G] [Letters G] [HMode] [Phase] [Among] [Circuits]
  {o' : Par (CountPar ξ) → ℕ} {T : ∀ w, HUnit w.1.b (o' w)} (hT : CountUnits ξ i o' T)
include hT

private theorem exists_time [Gates.Equipped G] :
    ∃ᵈ (s : Tape.Source) (C₀ : ℕ), ∀ (z : CountCase G ξ) C, 1 ≤ z.b → C₀ ≤ C →
    let N := z.bound C * (z.V.size + 1) * (z.V.size.log2 + 2) ^ C
    DeterministicTime s.det z.input N (· = (T z.par).circuit z.cut.trim) := by
  have given : NearLng CountCase.input CountCase.short (CountCase.input (G := G) (ξ := ξ)) := .self
  have circuit := given.snd.snd.snd
  have scale := NearLng.unary_of (given.fst.mk given.snd.fst) (n := fun z => z.a.scale z.n)
    (fun z => by simp only [leafCount, enc_mk, BinaryTree.size_cons]; omega)
      (fun part => (LweArgs.poly_scale part.fst part.snd :))
    fun z => by
      simp only [leafCount, enc_mk, enc_unary, enc_un, BinaryTree.size_cons, BinaryTree.size_ofUnary]
      omega
  have short : NearLng CountCase.input CountCase.short (CountCase.short (G := G) (ξ := ξ)) :=
    (given.fst.mk (scale.mk (given.snd.fst.mk (given.snd.snd.fst.mk circuit.qcirc_a)))).of_enc
      fun z => by simp only [enc_mk, enc_unary]
  have le := CountCase.le_par (G := G) (ξ := ξ)
  obtain ⟨s, d, time⟩ := exists_dtime_size (V := (·.V)) (short.hunit_circuit_resize (hT.poly.le le) (hT.cost.le le)
    circuit CountCase.polyU_inputs CountCase.polyU_outs)
      (fun z => by simp only [leafCount, enc_mk, BinaryTree.size_cons]; omega)
    (fun _ => le_rfl) fun _ => le_rfl
  refine ⟨s, 12 * d, fun z C hb hC => time z _ ?_⟩
  have short_le : (leafCount z.short + 2) ^ d ≤ z.bound C :=
    calc (leafCount z.short + 2) ^ d ≤ ((leafCount z.par + 2) ^ 2) ^ d := Nat.pow_le_pow_left z.leafCount_short_le d
      _ = (leafCount z.par + 2) ^ (2 * d) := (pow_mul ..).symm
      _ ≤ z.bound C := z.pow_leafCount_par_le hb (by omega)
  gcongr
  omega

private theorem exists_sizes [Gates.Equipped G] : ∃ᵈ C₀ : ℕ, ∀ (z : CountCase G ξ) C, 1 ≤ z.b → C₀ ≤ C →
    ((T z.par).circuit z.cut.trim).size ≤ z.bound C * (1 + z.V.gates.length) ∧
      ((T z.par).template G).size ≤ z.bound C := by
  obtain ⟨m, hm, gates⟩ :=
    (Composes.of (G := G) hT.poly hT.cost par_ins.bd par_outs.bd fun _ => le_rfl).gates
  have whole : (Ctx.of (Par (CountPar ξ))).Le (ParCtx _) id :=
    le_par Poly.self.fst Poly.self.snd.fst Poly.self.snd.snd
  obtain ⟨d, hd⟩ := ((hm.max ((PBd.const 6).mul hT.cost)).le whole).exists_le
  refine ⟨6 * d, fun z C hb hC => ?_⟩
  obtain ⟨gates_le, cost_le⟩ := max_le_iff.1 ((hd z.par).trans (z.pow_leafCount_par_le hb hC))
  refine ⟨(gates z.par z.cut rfl rfl).trans ?_, HUnit.size_template_le.trans cost_le⟩
  rw [QuantumCircuit.length_gates_resize]
  exact Nat.mul_le_mul_right _ gates_le

private theorem template_calls_le (z : CountCase G ξ) {C : ℕ} (hC : 2 * eCount i ≤ C) :
    ((T z.par).template G).calls ≤ (z.n * z.a.m / z.a.δ : ℝ) ^ C := by
  obtain ⟨valid, two_le, -⟩ := z.range
  rw [HUnit.calls_template]
  exact (Nat.cast_le.2 (hT.calls z.par)).trans (valid.count_le two_le hC)

variable [Gates.Lawful G] [Hosts G]

private theorem wf_circuit (z : CountCase G ξ) : ((T z.par).circuit z.cut.trim).WellFormed :=
  HUnit.WF.circuit (C := z.cut.trim) (hT.wf z.par) z.broken_cut.wf.trim

private theorem solves (env : Among.ok (Letters.env G)) (z : CountCase G ξ) (B) (hB : HasIndependentColumns B)
    (le : bitSize B ≤ z.b) : 1 - 2⁻¹ ^ z.n ≤
    (SIVP z.n (z.a.factor cB z.n)).wins B (((T z.par).circuit z.cut.trim).solver (O := fun _ => Family z.n) B) := by
  rw [orc_circuit_trim (V := z.cut) (hT.wf z.par) z.broken_cut.wf]
  exact (hT.post z.par _ env (z.broken_cut.by _)).2 B hB le

end

variable [Gates.Matrices G] [Gates.Lawful G]

attribute [local instance] sivpMethods

private theorem implemented_over [Letters G] [Gates.Equipped G] [HMode] [Phase] [Among] [Hosts G] [Circuits]
    [Circuits.Built] [HSlot.Listed] [Fact HMode.allow] (env : Among.ok (Letters.env G)) (i : ℕ) :
    ∃ᵈ (s : Tape.Source) (s' : Machine.Source) (C : ℕ), 2 * eB i ≤ C ∧ ∀ ξ, 1 ≤ ξ → ξ ≤ xi i →
      ImplementedSIVP G cLv i ξ cB C s.det s'.plain := by
  classical
  obtain ⟨o', T, hT⟩ := exists_countUnits (i := i) ⟨(xi_spec.1 i).1, le_rfl⟩
  obtain ⟨s, C₁, time⟩ := exists_time (G := G) hT
  obtain ⟨s', C₂, template⟩ :=
    ((hT.poly.hunit_template (G := G)).le (CountCase.le_par (G := G))).exists_fp
  obtain ⟨C₃, sizes⟩ := exists_sizes (G := G) hT
  obtain ⟨k, hk, arity⟩ := Gates.Bounded.exists_bound (G := G)
  obtain ⟨d, hd⟩ := exists_le_three_pow hk
  let U (a : LweArgs) (n b : ℕ) (V : QuantumCircuit G) : QuantumCircuit G := if h : a.InRange (xi i) cB n then
    (T (⟨⟨a, n⟩, b, h⟩, ⟨V.inputQubits⟩, ⟨a.outs⟩)).circuit (V.resize V.inputQubits a.outs).trim else V
  let S (a : LweArgs) (n b x : ℕ) : Σ S : Template G, ℕ → Template.Step S.qubits S.registerCount G →
      List (G × List ℕ) :=
    if h : a.InRange (xi i) cB n then
      ⟨_, (exists_copied Gates.Equipped.own (T (⟨⟨a, n⟩, b, h⟩, ⟨x⟩, ⟨a.outs⟩))).choose⟩
    else ⟨⟨0, 0, []⟩, fun _ _ => []⟩
  obtain ⟨polyTime, maps⟩ := template (C₁ + C₂ + C₃ + 2 * eCount i + 2 * eB i + 3 ^ d) (by omega)
  refine ⟨s, s', _, by omega, fun ξ hξ hξ' => ⟨U,
    fun a n b x => (S a n b x).1, fun a n b x => (S a n b x).2,
    ⟨polyTime, fun ⟨⟨a, n, b, V⟩, hr, hV⟩ => ?_⟩, fun a n b V hr hV hb => ?_⟩⟩
  all_goals replace hr := hr.mono hξ hξ'
  · simp only [S, dite_eq_left hr]
    exact maps ⟨a, n, b, V, hr, hV⟩
  let z : CountCase G (xi i) := ⟨a, n, b, V, hr, hV⟩
  obtain ⟨circuit_size, template_size⟩ := sizes z (C₁ + C₂ + C₃ + 2 * eCount i + 2 * eB i + 3 ^ d) hb (by omega)
  have written := (exists_copied Gates.Equipped.own (T z.par)).choose_spec z.cut (hT.wf z.par)
  have register : z.cut.usedCount ≤ (C₁ + C₂ + C₃ + 2 * eCount i + 2 * eB i + 3 ^ d) * V.gates.length :=
    (usedCount_resize_le (fun g => (arity g).1) V ..).trans (Nat.mul_le_mul_right _ (hd.trans (Nat.le_add_left ..)))
  unfold U S
  beta_reduce
  rw [dite_eq_left hr, dite_eq_left hr]
  exact ⟨time z _ hb (by omega), wf_circuit hT z, HUnit.unitary_circuit, circuit_size, template_size,
    template_calls_le hT z (by omega), ⟨_, renumbers_resize V a.outs, ⟨_, register, written⟩,
      HUnit.implements_circuit z.broken_cut.wf (hT.wf z.par),
      (hT.builds z.par).template z.broken_cut.wf (hT.wf z.par) env⟩, solves hT env z⟩

variable (G) [Gates.Turned G]

omit [Gates.Turned G] in
/-- No assumption. Lemma 18.8, second claim, for the numbers `ξ` up to `ξ_i`: the template,
and the circuit that results when the given circuit is put in for its calls. -/
theorem exists_implementedAt {τ₀} (words : Words G τ₀) (i : ℕ) : ∃ᵈ (s : Tape.Source) (s' : Machine.Source) (C : ℕ),
    2 * eB i ≤ C ∧ ∀ ξ, 1 ≤ ξ → ξ ≤ xi i → let _ : Circuits := ⟨τ₀, .of G⟩
      ImplementedSIVP G cLv i ξ cB C s.det s'.plain := by
  obtain ⟨_, _, W, worded⟩ := words
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  let among := Among.only (Letters.env G)
  let circuits : Circuits := ⟨τ₀, .of G⟩
  have built := Circuits.built_over worded rfl
  have tests : Fact HMode.allow := ⟨trivial⟩
  exact implemented_over rfl i

/-- No assumption. P03 Lemma 18.8, for the numbers `ξ` of the level `i`; the second form has one constant. -/
theorem exists_callsAndGatesAt (i : ℕ) :
    ∃ᵈ (r : MadeA) (r' : MadeM) (d : ℕ) (s : Tape.Source) (s' : Machine.Source) (C : ℕ), ∀ ξ, 1 ≤ ξ → IsLevel ξ i →
      CallsAndGates G ξ cB (2 * eB i) (.made r r' d) C s.det s'.plain ∧
        CallsAndGates G ξ cB C (.made r r' d) C s.det s'.plain := by
  obtain ⟨τ₀, words⟩ := exists_words G
  obtain ⟨r, r', d, carried⟩ := exists_carriedAt G words i
  obtain ⟨s, s', C, le, implemented⟩ := exists_implementedAt G words i
  refine ⟨r, r', d, s, s', C, fun ξ one_le level => ?_⟩
  have both : CallsAndGates G ξ cB (2 * eB i) (.made r r' d) C s.det s'.plain :=
    ⟨inferInstance, sivpMethods, cLv, i, quickB, ⟨by decide, cLv_le_cB⟩, level, fun φ =>
      ⟨Form.quickTurns words, carried ξ one_le level.le φ, by rintro rfl; exact implemented ξ one_le level.le⟩⟩
  exact ⟨both, both.oneConstant le⟩

end QL.P03
