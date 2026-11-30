/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P04.Machine.Bits.Basic
import QL.P04.Machine.Sample
import QL.Text.Alg.Law.Chance
import QL.Run.Texts.Compose
import QL.Close.Words.Shapes
import QL.P04.Machine.Candidate
import QL.Algo.Draw.Klein.Rules
import QL.Algo.Lattice.Rat.Chol
import QL.P04.Coarse.Coarse
import QL.P04.Coarse.RungProof
public import QLStatement.P04.Side.Claims
import QL.P04.Machine.Rational
import QL.Text.Alg.Law.Weights
import QL.Data.Real.Fun
import QL.Text.Alg.Hosted.Budget

/-! # Paper 4, Proposition A.1: the machines are correct, and they run in polynomial time -/

public section

namespace QL.P04

open Euclid Alg
open scoped ENNReal

/-! ## Appendix A.5: the time of an estimate -/

section
@[instance_reducible] instance : InterfaceCode luckSig := @instInterfaceCodeAdd ⟨ℕ, fun _ => ℕ⟩ ⟨ℚ × ℚ, fun _ => ℤ⟩ _ _

/-- What holds of the outputs of the sampling procedures. -/
private def luckAns (ν : ℕ) : AllowedAnswers luckSig
  | .inl a => fun y : ℕ => y < a
  | .inr x => fun z : ℤ => |z - x.2| ≤ 2 ^ ν * (x.1 + 1)

private theorem sure_int {ans} {sq c : ℚ} {p : ℕ} (hs : 1 ≤ sq) :
    (sampleZ sq c p).Sure ans fun z => |z - c| ≤ 2 ^ p * (sq + 1) := by
  have le : (p + 1 : ℚ) ≤ 2 ^ p := mod_cast p.lt_two_pow_self
  exact (sure_sampleZ_rat hs).mono fun _ h => h.trans (by gcongr)

variable {Γ : Ctx} {P : Γ.ι → Par} {a : Γ.ι → ℚ} {ν : Γ.ι → ℕ}

@[poly] private theorem timed_drawMod {q : Γ.ι → ℕ} (hq : Poly Γ q) :
    Brisk Γ (fun i => luckAns (ν i)) fun i => drawMod (q i) :=
  .bind (.ask (S := fun _ => luckSig) (q := fun i => .inl (q i)) ((PolyT.const _).cons hq)
    ((Small.nat_le hq).mono fun _ _ h => le_of_lt h)) (by poly)

@[poly] private theorem timed_drawInt {sq c : Γ.ι → ℚ} (hν : PolyU Γ ν) (hs : Poly Γ sq) (hc : Poly Γ c) :
    Brisk Γ (fun i => luckAns (ν i)) fun i => drawInt (sq i) (c i) := by
  have small := Small.int_abs_le (Γ := Γ) (a := fun i => ⌈|c i| + 2 ^ ν i * (sq i + 1)⌉) (by poly)
  refine .ask (S := fun _ => luckSig) (q := fun i => .inr (sq i, c i)) (by poly)
    (small.mono fun i z (near : |z - c i| ≤ _) => Int.cast_le (R := ℚ).1 (Int.cast_abs.trans_le ?_))
  exact le_trans (by linarith [abs_sub_abs_le_abs_sub (z : ℚ) (c i)]) (Int.le_ceil _)

private theorem timed_klein {r : Γ.ι → ℕ} {A U : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ} {δ : ∀ i, Fin (r i) → ℚ}
    (hν : PolyU Γ ν) (size : Poly Γ A) (hU : Poly Γ U) (hδ : Poly Γ δ) (pd : ∀ i, (A i).PosDef)
    (ldl : ∀ i, (U i, δ i) = (ldlU (A i), gsSq (A i))) :
    Brisk Γ (fun i => luckAns (ν i)) fun i => klein (U i) (δ i) := by
  let R i l : ℚ := 2 ^ ν i * (1 / δ i l + 1)
  have pos i l : 0 < δ i l := (gsSq_pos (pd i) l).trans_eq (congrFun (Prod.mk.inj (ldl i)).2 l).symm
  have half i l : 1 / 2 ≤ R i l := one_half_lt_one.le.trans
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (le_add_of_nonneg_left (one_div_pos.2 (pos i l)).le))
  have enum := hU.enum_of_matrix
  have radius : Poly Γ R := .lam enum (by poly [R])
  refine Klein.brisk_pass enum.un (fun _ => Klein.later_near) (fun i l z => .step_bind fun x drawn => ?_)
    (Klein.small_near (t := fun _ => 0) size enum.un (by poly) radius pd half) (by poly)
  rw [← center_eq_ctr, ← (Prod.mk.inj (ldl i)).1]
  exact drawn

private derive_poly Fam.order Fam.topIdx Fam.atList

variable {x : ∀ i, Scale ℚ (P i).n} {E : ∀ i, Matrix (Fin (x i).r) (Fin (x i).r) ℚ}
  {V : ∀ i, Fin (P i).k → Matrix (Fin (P i).n) (Fin (P i).n) ℤ} {D : ∀ i, Forms (P i) (x i)}

/-- The lists of basis vectors are known: in the order of Lemma 5.2, of block `k`, and of each block `i < k`. -/
private structure Listed (Γ : Ctx) (P : Γ.ι → Par) (x : ∀ i, Scale ℚ (P i).n) : Prop where
  order : Poly Γ fun i => (x i).F.order (P i).k
  top : Poly Γ fun i => (x i).F.topIdx (P i).k
  levels : Poly Γ fun i (l : Fin (P i).k) => (x i).F.atList l

local_rules [le, weaken] Listed

private theorem Listed.enum (h : Listed Γ P x) : PolyEnum Γ fun i => Fin ((x i).F.order (P i).k).length :=
  .fin h.order.un_length

private derive_poly lowInv given (order : Poly Γ fun i => (x i).F.order (P i).k)

private derive_poly inverses [Scale.U, Removed.at]
  given (h : Told Γ P a), (level : Poly Γ fun j => (x j).F.atList (i j))

@[poly] private theorem timed_gramHat (h : Told Γ P a) (hν : PolyU Γ ν) (hx : Poly Γ x) (hE : Poly Γ E) :
    Brisk Γ (fun i => luckAns (ν i)) fun i => gramHat (P i) (ν i) (x i) (E i) := by
  have hR := h.R
  have hr := polyU_scale hx
  poly [gramHat]

private derive_poly block as Brisk (luckAns ν)
  given (h : Told Γ P a), (level : Poly Γ fun j => (x j).F.atList (i j))

/-- The data that the samples read are known, and the procedure of Lemma A.3 takes polynomial time on them. -/
private structure Read (Γ : Ctx) {P : Γ.ι → Par} {x : ∀ i, Scale ℚ (P i).n} (ν : Γ.ι → ℕ) (D : ∀ i, Forms (P i) (x i)) :
    Prop where
  V : Poly Γ fun i => (D i).V
  row : Poly Γ fun i => (D i).row
  sch : Poly Γ fun i => (D i).sch
  klein : Brisk Γ (fun i => luckAns (ν i)) fun i => klein (D i).U (D i).δ

local_rules [weaken] Read

@[poly]
private theorem timed_sampleHat {c : Γ.ι → ℕ} (h : Told Γ P a) (hν : PolyU Γ ν) (hx : Poly Γ x) (lists : Listed Γ P x)
    (hD : Read Γ ν D) (hc : Poly Γ c) :
    Brisk Γ (fun i => luckAns (ν i)) fun i => sampleHat (P i) (a i) (ν i) (x i) (D i) (c i) := by
  have hcs := h.cs
  have hr := polyU_scale hx
  have row := hD.row
  have sch := hD.sch
  have order := lists.order
  refine .bind (.bind hD.klein (.step _ .var)) ?_
  refine .bind (.tab (by poly) (block.brisk hD.V.weaken.weaken (by poly) .var h.weaken.weaken
    (lists.levels.weaken.weaken.app .var))) ?_
  poly

private derive_poly drawTri [blk] as Brisk (luckAns ν) given (h : Told Γ P a)

@[poly]
private theorem timed_queryHat {c : ∀ i, Option (Fin ((P i).cs + 1))} (h : Told Γ P a) (hν : PolyU Γ ν) (hx : Poly Γ x)
    (lists : Listed Γ P x) (hD : Read Γ ν D) (hc : Poly Γ c) :
    Brisk Γ (fun i => luckAns (ν i)) fun i => queryHat (P i) (a i) (ν i) (x i) (D i) (c i) := by
  poly [queryHat]

/-- What holds of the draws and of the answers of the oracle. -/
private def luckyAns (P : Par) (ν : ℕ) : AllowedAnswers P.Lucky :=
  (luckAns ν).add fun x o => ∀ y ∈ o, leafCount y ≤ P.bd x

/-- Steps 3 and 4 of the distinguisher. -/
@[poly] theorem timed_judge {Q : ∀ i, (P i).Call → (P i).Query} {ans} (h : Given Γ P a) (hQ : Poly Γ Q) :
    Brisk Γ ans fun i => (P i).judge (Q i) := by
  have hcs := h.cs
  have hrs := h.rs
  refine .bind (.tab (by poly) ?_) (by poly [Par.Differ, Par.frac])
  exact .bind (.ask (show Poly _ _ by poly [Par.write]) .option_bool) (by poly)

@[poly]
private theorem timed_distinguisher (h : Told Γ P a) (hν : PolyU Γ ν) (hx : Poly Γ x) (lists : Listed Γ P x)
    (hD : Read Γ ν D) :
    Brisk Γ (fun i => luckyAns (P i) (ν i)) fun i => distinguisher (P i) (a i) (ν i) (x i) (D i) := by
  have hcs := h.cs
  have hrs := h.rs
  have calls : PolyEnum Γ fun i => (P i).Call := by poly
  refine .bind (.inl (.tab calls ?_)) (.inr (timed_judge h.toGiven.weaken .var))
  exact timed_queryHat h.weaken hν.weaken hx.weaken lists.weaken hD.weaken Poly.var.fst

private theorem timed_repeatAt {Ω : ∀ i, Matrix (Fin (x i).r) (Fin (x i).r) ℚ} {t : ∀ i, Fin (x i).r}
    (h : Told Γ P a) (hν : PolyU Γ ν) (hx : Poly Γ x) (lists : Listed Γ P x) (hV : Poly Γ V) (hΩ : Poly Γ Ω)
    (ht : Poly Γ t) (pd : ∀ i, (lowInv (P i) (x i) (Ω i)).PosDef) :
    Brisk Γ (fun i => luckyAns (P i) (ν i)) fun i => repeatAt (P i) (a i) (ν i) (x i) (V i) (Ω i) (t i) := by
  have enum := lists.enum
  have order := lists.order
  refine .step_share (by poly) fun sch => .step_share (lowInv.poly hΩ.weaken order.weaken) fun A => ?_
  refine .step_let (poly_ldl A fun p => pd _) (.step_share (by poly) fun test =>
    .ite test.eq_true (.pure (.const _)) (.step_share (by poly) fun row => ?_))
  exact timed_distinguisher (h.le Ctx.Le.refl.ext⁺) hν.weaken⁺ hx.weaken⁺ (lists.le Ctx.Le.refl.ext⁺)
    ⟨hV.weaken⁺, row, sch.weaken⁺, timed_klein hν.weaken⁺ A.weaken⁺ Poly.var.weaken.weakenSub.weaken.fst
      Poly.var.weaken.weakenSub.weaken.snd (fun p => pd _) fun p => p.1.1.1.2.2⟩

private theorem timed_repeatHat (h : Told Γ P a) (hν : PolyU Γ ν) (hx : Poly Γ x) (lists : Listed Γ P x)
    (hV : Poly Γ V) (hE : Poly Γ fun i => ldlRoot (ν i) (x i).H) :
    Brisk Γ (fun i => luckyAns (P i) (ν i)) fun i =>
      repeatHat (P i) (a i) (ν i) (x i) (V i) (ldlRoot (ν i) (x i).H) := by
  classical
  have regular (i Ω) (drawn : (gramHat (P i) (ν i) (x i) (ldlRoot (ν i) (x i).H)).inl.Out (luckyAns (P i) (ν i)) Ω)
      (ne : ¬Ω.det = 0) : (lowInv (P i) (x i) Ω).PosDef := by
    obtain ⟨v, rfl⟩ := gramHat_sure _ (out_inl.1 drawn)
    exact lowInv_posDef ((posSemidef_gramOf v).posDef_iff_det_ne_zero.2 (isUnit_det_re (Ne.isUnit ne)).ne_zero)
  refine .congr (.option_elim (o := fun i => (x i).F.topIdx (P i).k) (t := fun _ => .pure false)
    (f := fun i t => (gramHat (P i) (ν i) (x i) (ldlRoot (ν i) (x i).H)).inl.bind fun Ω =>
      (Alg.step [9, 5, 4, 0] (decide (Ω.det = 0))).bind fun b =>
        if b then .pure false else repeatAt (P i) (a i) (ν i) (x i) (V i) Ω t) lists.top (.pure (.const _)) ?_)
    fun i => ?_
  · refine .bind (.inl (timed_gramHat h.weaken hν.weaken hx.weaken hE.weaken))
      (.step_share (by poly) fun singular => .ite singular.eq_true (.pure (.const _)) ?_)
    exact timed_repeatAt (h.le Ctx.Le.refl.ext⁺) hν.weaken⁺ hx.weaken⁺ (lists.le Ctx.Le.refl.ext⁺) hV.weaken⁺
      Poly.var.weaken.weakenSub Poly.var.weaken.weaken.weakenSub
      fun p => regular _ _ p.1.1.2.2 (by simpa using p.2)
  · unfold repeatHat
    cases (x i).F.topIdx (P i).k <;> rfl

/-- A repetition, with random bits. -/
private theorem timed_withCoins (h : Told Γ P a) (hν : PolyU Γ ν) (hx : Poly Γ x) (lists : Listed Γ P x)
    (hP : ∀ i, (P i).Ok) (hv : ∀ i, (P i).Estimable (x i)) (hV : Poly Γ fun i => inverses (P i) (x i))
    (hE : Poly Γ fun i => ldlRoot (ν i) (x i).H) : Brisk Γ (fun i => Common.askAns (P i).bd) fun i =>
      (repeatHat (P i) (a i) (ν i) (x i) (inverses _ (x i)) (ldlRoot (ν i) (x i).H)).subst (withCoins (P i) (ν i)) := by
  have nonneg (i) : 0 ≤ a i := by exact_mod_cast (sq_nonneg _).trans_eq (h.sq i).symm
  let asked (i) :=
    (repeatHat (P i) (a i) (ν i) (x i) (inverses _ (x i)) (ldlRoot (ν i) (x i).H)).Asked (luckyAns (P i) (ν i))
  have specified (i q) (o : asked i q) : Sum.elim luckOk ⊤ q := by
    obtain ⟨j, -, hF, -⟩ := (hv i).fam
    exact (repeatHat_meets (hP i) (nonneg i) hF).asks.of_top q o
  refine (timed_repeatHat h hν hx lists hV hE).subst
    (.query_add (S := fun _ => luckSig) (h := fun i => withCoins (P i) (ν i)) (ans := fun i => Common.askAns (P i).bd)
      (P := asked) (.inl ?_) ?_) ?_ ?_
  · exact .query_add (h := fun i => lucky (ν i)) (ans := fun _ => ⊤) (P := fun i q => asked i (.inl q))
      (Draw.swift_unif .var hν.weaken) (sampleZ.brisk (Poly.fst .var) (Poly.snd .var) hν.weaken)
  · exact .ask ((PolyT.const _).cons (Poly.var (α := fun i => (P i).Asked))) .option_bool
  · rintro i ((q | q) | q) o
    exacts [.inl (Draw.sure_unif (specified _ _ o)), .inl (sure_int (specified _ _ o)), fun _ h => h]
  · rintro i ((q | q) | q)
    exacts [trivial, (event_sampleZ q.1 q.2 (ν i)).inl, trivial]

@[poly]
theorem timed_estimateHat {x : ∀ i, Scale ℚ (P i).n} (h : Told Γ P a) (hν : PolyU Γ ν) (hx : Poly Γ x)
    (hP : ∀ i, (P i).Ok) (hv : ∀ i, (P i).Estimable (x i)) :
    Brisk Γ (fun i => Common.askAns (P i).bd) fun i => estimateHat (P i) (a i) (ν i) (x i) := by
  have count : PolyU Γ fun i => 2 ^ (3 * (P i).lg) :=
    (h.inv.un_pow 3).congr fun _ => by simp only [← pow_mul, mul_comm]
  have hlg := h.lg
  have order : Poly Γ fun i => (x i).F.order (P i).k := by poly
  have top : Poly Γ fun i => (x i).F.topIdx (P i).k := by poly
  have levels : Poly Γ fun i (l : Fin (P i).k) => (x i).F.atList l := by poly
  have lists : Listed _ P x := ⟨order, top, levels⟩
  refine .step_share (poly_ldlRoot hν (by poly) fun i => (hv i).posDef) fun hE => .step_share
    (.lam (.fin h.k.weaken)
      (inverses.poly hx.weaken.weaken .var h.weaken.weaken (levels.weaken.weaken.app .var))) fun hV => ?_
  have repetition := timed_withCoins h.weaken.weaken hν.weaken⁺ hx.weaken⁺ lists.weaken.weaken (fun _ => hP _)
    (fun _ => hv _) hV hE.weaken
  poly

end

/-! ## Proposition A.1: the machines, as texts with coins and the oracle -/

section
variable {P : Par} {a d : ℚ} {β : ℕ} {L : Matrix (Fin P.n) (Fin P.n) ℚ}
  {𝒪 : Common.RandomFunction P.Asked fun _ => Bool}

/-- There is always a `2ε`-accurate estimate in `[0, 1]`. -/
private theorem est_solvable {O : Oracle P.Query} : (P.estTask (𝕜 := ℚ) O).Solvable := by
  intro x valid
  have eps_pos : (0 : ℝ) < P.eps := mod_cast Par.eps_pos
  have eps_le : (P.eps : ℝ) ≤ 1 := mod_cast Par.eps_le_one
  obtain ⟨nonneg, le_one⟩ := Par.accept_mem (O := O) (F := x.F) (H := re x.H)
  obtain ⟨y, lt_y, y_lt⟩ := exists_rat_btwn (lt_add_of_pos_right ((1 - P.eps) * P.accept O x.F (re x.H)) eps_pos)
  refine ⟨sq_nonneg _, pow_le_one₀ Par.eps_pos.le Par.eps_le_one, y, ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩
  · exact_mod_cast (by nlinarith : (0 : ℝ) ≤ y)
  · exact_mod_cast (by nlinarith : (y : ℝ) ≤ 1)
  all_goals nlinarith

/-- The sampling of Appendix A.3 is one of the procedures that Lemma 7.4 allows: `v` satisfies (7.4) with probability
at least `1/30` (`drawV_prob`; `drawTask` allows the error `29/30`). -/
private theorem drawV_le (hP : P.Ok) {ν : ℕ} {x : Cand ℚ P.n} (modest : P.Modest ν x.Q)
    (primal : Primal P.h (re x.Q) (re x.S)) {R} (root : NearRoot ν (2 ^ P.lg) x.S R) (f) :
    (drawV ν (4 ^ (ν / 4) * app (2 * Real.pi) ν) R).wp (Laws.fair.fn 0) 0 f ≤ P.drawTask.laws.fn 0 x f := by
  set w := 4 ^ (ν / 4) * app (2 * Real.pi) ν
  let T : Task ⟨Unit, fun _ => (drawSig ℚ P.n).Answer x⟩ :=
    {Valid := ⊤, Ok := ⊤, Good _ := P.drawTask.Good x, eps _ := P.drawTask.eps x}
  have draws : T.Implements ⊤ .fair fun _ => drawV ν w R := ⟨fun _ _ _ _ => trivial, fun _ _ =>
    (drawV_prob modest primal root (le_trans (by norm_num) hP.pow_le_n)).trans_eq (by simp [T, Par.drawTask])⟩
  -- a good `v` exists: the sampling ends, as it takes polynomial time, and it fails with probability less than 1
  have solvable : T.Solvable := by
    refine draws.solvable (p := 1) (fun _ _ _ => trivial) Laws.nonempty_fair
      (fun _ _ => by norm_num [T, Par.drawTask]) fun _ _ => ?_
    have given := Poly.given (x := fun _ : Unit => (UnaryNumber.mk P.n, UnaryNumber.mk x.f, UnaryNumber.mk ν, w, R))
    obtain ⟨E, -, finite⟩ :=
      (timed_drawV given.fst given.snd.fst given.snd.snd.fst given.snd.snd.snd.fst given.snd.snd.snd.snd).events
    exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) <|
      (Alg.events_mono fun _ _ _ => trivial).trans (finite ())
  exact (draws.wp_le (fun _ _ _ => trivial) solvable (q := ()) trivial f).trans
    (add_le_add le_rfl (biSup_mono fun _ hμ _ => hμ trivial))

/-- Step 3 of Algorithm 7.11 with this sampling is among its runs with the procedures that Lemma 7.4 allows. -/
private theorem candidateHat_le (hP : P.Ok) {ν : ℕ} {x : Cand ℚ P.n} (fit : P.RungFitting ν (.inr x)) (f) :
    (candidateHat P ν x).wp (Laws.fair.fn 0) 0 f ≤
      (candidate P x (.ask (S := drawSig ℚ P.n) x)).wp (P.drawTask.laws.fn 0) 0 f := by
  have through {S : Interface} (draw : Alg S ((drawSig ℚ P.n).Answer x)) : candidate P x draw =
      (candidate P x (.ask (S := ⟨Unit, fun _ => (drawSig ℚ P.n).Answer x⟩) ())).subst fun _ => draw :=
    by rw [candidate, candidate, subst_tries]; rfl
  refine wp_le_const (t := rootHat ν x.S) fun R root => ?_
  obtain ⟨modest, primal⟩ := fit
  have near := rootHat_sure modest primal R (root.mono fun _ _ _ => trivial)
  have drawn : (candidate P x (drawV ν (4 ^ (ν / 4) * app (2 * Real.pi) ν) R)).wp (Laws.fair.fn 0) 0 f ≤
      (candidate P x (.ask (S := drawSig ℚ P.n) x)).wp (P.drawTask.laws.fn 0) 0 f := by
    rw [through (drawV ν _ R), through (.ask (S := drawSig ℚ P.n) x)]
    exact wp_subst_le_of_asked (ans := ⊤) (fun _ _ _ _ => trivial) (fun _ _ => drawV_le hP modest primal near) f
  exact drawn

/-- Estimates and choices of the machines have the form that Appendix A.2 assumes. -/
private theorem stepHat_sure {ans} :
    ∀ q, P.Fitting (P.prec β) q → (stepHat P (P.prec β) a q).Sure ans (P.ratAns (P.prec β) q)
  | .inl x, _ => (estimateHat_sure x).of_top
  | .inr _, fit => .inl fun _ o => ⟨fit, o.mono fun _ _ _ => trivial⟩

/-- The same for the matrices `v` of step 3. -/
private theorem rungHat_sure {ans} : ∀ q, P.RungFitting (P.prec β) q →
    (rungHat P (P.prec β) a q).Sure ans (P.rungAns (P.prec β) q)
  | .inl q, fit => stepHat_sure q fit
  | .inr x, fit => .inl <| Sure.of_top <| .bind (rootHat_sure fit.1 fit.2) fun _ root => .step_bind <|
    (candidate_drawn x _).mono fun _ found v hv => ⟨(found v hv).1, drawV_sure fit.1 fit.2 root v (found v hv).2⟩

/-- Every estimate and every choice makes a call or a round of a loop before it ends. -/
private theorem stepHat_event : ∀ q, (stepHat P (P.prec β) a q).Event
  | .inl x => estimateHat_event x
  | .inr q => (pickHat_event q).inl

/-- The calls of `marked t` are the calls and the rounds of `t`. -/
private theorem wp_marked {S : Interface} {α : Type} {E : Fn (S ⊞ .fn Unit fun _ => Unit)}
    (round : ∀ f, E (.inr ()) f ≤ 1 + f ()) {ans} (hE : E.Good ans) (t : Alg S α) (f) :
    (marked t).wp E 0 f ≤ t.wp (fun q => E (.inl q)) 1 f := by
  induction t with
  | pure | note | ask => rfl
  | bind t k first next => exact (Alg.wp_mono hE fun a _ => next a f).trans (first _)
  | loop b s body =>
    refine le_iInf₂ fun X hX => Alg.wp_loop_le X (fun s => (zero_add _).trans_le (le_trans ?_ (hX s))) s
    exact (round _).trans (add_le_add_right (body s _) 1)

/-- A bound for the calls and rounds of `t` is a bound for the calls of `marked t`. -/
private theorem counted_of_events {S S' : Interface} {α : Type} {t : Alg S α} {h : ∀ q, Alg S' (S.Answer q)} {N : ℕ}
    (few : t.events (.on fun q => (h q).Out ⊤) ≤ (N : ℕ)) : Counted t h N := fun out => by
  let ans q := (Alg.either (S₂ := .fn Unit fun _ => Unit) h (fun _ => .pure ()) q).Out ⊤
  have round (f : Unit → ℝ≥0∞) : (Laws.on ans).fn 1 (.inr ()) f ≤ 1 + f () :=
    add_le_add_right (iSup₂_le fun μ _ => (ENNReal.tsum_mul_right (a := f ())).trans_le (by simp)) 1
  have unused := Alg.wp_budget_le (g := fun o => o.elim 1 fun _ => 0) (Laws.good_of (fun _ _ h => h) 0)
    ((wp_marked round (Alg.good_on ..) t 0).trans few)
  exact ((Alg.out_subst.1 out).le_wp_on.trans (unused.trans_eq Alg.wp_zero)).not_gt one_pos

/-- If the texts `h q` answer the calls that are asked with `allowed` laws, the output of `t` with `h` has the law of
the output of `t` with fresh samples from these laws. -/
private theorem exists_answered {S S' : Interface} {α : Type} {t : Alg S α} {h : ∀ q, Alg S' (S.Answer q)}
    {L : Laws S'} {ans : AllowedAnswers S} {allowed : ∀ q, PMF (S.Answer q) → Prop} {N : ℕ}
    (some_answer : ∀ q, Nonempty (S.Answer q)) (sure : ∀ q, t.Asked ans q → (h q).Sure L.ans (ans q))
    (law : ∀ q, t.Asked ans q → ∃ μ, (h q).Dist L μ ∧ allowed q μ) (few : t.events (.on ans) ≤ N) :
    ∃ K, AnsweredAs t K allowed ∧ AtMost t (.fresh K) N ∧
      ∃ μ, (t.subst h).Dist L μ ∧ ∀ A, t.chance (.fresh K) A = μ.prob A := by
  classical
  have total q : ∃ μ, t.Asked ans q → (h q).Dist L μ ∧ allowed q μ := by
    by_cases asked : t.Asked ans q
    · exact (law q asked).imp fun _ good _ => good
    · exact ⟨.pure (some_answer q).some, fun e => (asked e).elim⟩
  choose K hK using total
  let seen : AllowedAnswers S := (Laws.one K).ans
  have fresh history q : Interface.Oracle.fresh K history q ∈ Laws.on seen q := fun a ha => ⟨_, rfl, ha⟩
  have inside q (asked : t.Asked ans q) a (ha : seen q a) : ans q a := by
    obtain ⟨_, rfl, ha⟩ := ha
    exact sure q asked a ((hK q asked).1.below.out ha)
  have asked := (mono_of_asked inside).2
  have count : t.events (.on seen) ≤ N := (events_le_of_asked inside).trans few
  refine ⟨K, fun n x hx call made => ?_, atMost fresh count, ?_⟩
  · let price q : ℝ≥0∞ := if t.Asked ans q then 0 else 1
    have free : t.wp ((Laws.on seen).fn price) 0 0 ≤ 0 :=
      (wp_mono_fn (good_on seen 0) le_rfl fun q o f => by simp [Laws.fn, price, asked q o]).trans_eq wp_zero
    have cost : x.cost price 0 0 ≤ 0 := (cost_le_wp fresh price 0 0 hx).trans (by simpa using free)
    have part : price call.1 ≤ (x.history.map fun e => price e.1).sum :=
      List.single_le_sum (fun _ _ => zero_le) _ (List.mem_map_of_mem made)
    have zero : price call.1 ≤ 0 := (part.trans (le_self_add.trans le_self_add)).trans cost
    exact (hK _ (by simpa [price] using zero)).2
  · obtain ⟨ν, hν⟩ := exists_dist (t := t) (O := K) (ne_top_of_le_ne_top (ENNReal.natCast_ne_top N)
      ((wp_mono_laws (L' := .on seen) (fun q μ e a ha => ⟨μ, e, ha⟩) (fun _ => zero_le) le_rfl).trans count))
    refine ⟨ν, fun f => (wp_subst ..).trans (.trans ?_ (hν f)), fun _ => hν.chance⟩
    exact wp_congr_fn ((Laws.one K).good 0) (fun q o => funext fun f =>
      ((hK q (asked q o)).1 f).trans (Law.ask (L := .one K) rfl f).symm) f

variable (h : P.Posed a β L d)
include h

/-- The estimates are accurate up to the error that (5.1) allows, and the choices are allowed. -/
private theorem stepHat_le : ∀ q, P.Askable q → P.Fitting (P.prec β) q → ∀ f,
    (stepHat P (P.prec β) a q).wp ((Common.askLaws P.bd 𝒪.spec).fn 0) 0 f ≤
      ((P.estTask (P.oracle 𝒪)).laws.add (.on (ratChoices P (P.prec β)))).fn 0 q f
  | .inl _, v, _ => (estimateHat_implements h.ok h.sq (h.ok.le_prec β)).wp_le (fun _ _ _ => trivial) est_solvable v
  | .inr q, _, fit => Alg.wp_le_on (h := fun q => stepHat P (P.prec β) a (.inr q)) (T := 0) (Laws.good _ 0)
    (stepHat_sure (.inr q) fit) Alg.wp_zero.le

/-- The first machine is among the runs of Algorithm 6.2 on rational data. -/
private theorem fineHat_le (hF : P.Fine) (A : Bool → Prop) :
    (fineHat P a L d β).prob (Common.askLaws P.bd 𝒪.spec) A ≤
      (fine L d).prob ((P.estTask (P.oracle 𝒪)).laws.add (.on (ratChoices P (P.prec β)))) A :=
  Alg.prob_subst_le_of_asked (fun q o => stepHat_sure q (h.fine_fits hF q o)) fun q o =>
    stepHat_le h q ((fine_meets h.ok hF ratChoices_fine h.unit_re h.pos_re).asks q o) (h.fine_fits hF q o)

/-- The second machine is among the runs of Algorithm 7.14 on rational data. -/
private theorem coarseHat_le (hC : P.Coarse) (A : Bool → Prop) :
    (coarseHat P a L d β).prob (Common.askLaws P.bd 𝒪.spec) A ≤ (coarse L d).prob
      (((P.estTask (P.oracle 𝒪)).laws.add (.on (ratChoices P (P.prec β)))).add P.drawTask.laws) A := by
  have asks := coarseText_asks (est := P.estAns) (a := candAns P (P.prec β)) (h.room.setting hC) h.unit_re h.pos_re
    fun _ _ found v hv => (found v hv).1
  have fits := h.coarseText_fits hC
  refine wp_subst_le_of_asked (fun q o => rungHat_sure q (fits q o)) ?_ _
  rintro (q | x) o f
  · exact stepHat_le h q (asks _ o) (fits _ o) f
  · rw [rungHat, drawing, wp_inl, wp_inr]
    exact candidateHat_le h.ok (fits _ o) f

private theorem fine_events (hF : P.Fine) : (fine L d).events (.on (P.ratAns (P.prec β))) ≤ (2 ^ P.lg : ℕ) :=
  ((thm_fine h.ok hF ratChoices_fine h.unit_re h.pos_re).1 _).trans_eq (by simp)

/-- Proposition A.1, the count of Theorem 6.3: with the answers of the procedures of the first machine, there are at
most `1/ε` calls and rounds of loops. -/
theorem fineCount (hF : P.Fine) : FineCount P a L d β := counted_of_events <|
  (events_le_of_asked fun q o => stepHat_sure q (h.fine_fits hF q o)).trans (fine_events h hF)

/-- The same for the second machine and Theorem 7.15; the draws in step 3 of Algorithm 7.11 are one call. -/
theorem coarseCount (hC : P.Coarse) : CoarseCount P a L d β := counted_of_events <|
  (events_le_of_asked fun q o => rungHat_sure q (h.coarseText_fits hC q o)).trans (h.coarseText_events hC)

/-- Remark 7.17 for the text `coarseHat`, under its hypothesis that `nd_min` is multiplicative. -/
theorem coarseHat_dense (BQ : BostMultiplicativity) (hC : P.Coarse) (yes : minNormalizedDet (rowLat (re L)) ≤ d) :
    (coarseHat P a L d β).prob (Common.askLaws P.bd 𝒪.spec) (· ≠ true) ≤ 0.1 :=
  (coarseHat_le h hC _).trans (rem_dense BQ (h.room.setting hC) h.unit_re h.pos_re yes)

end

section
variable {Γ : Ctx} {P : Γ.ι → Par} {a d : Γ.ι → ℚ} {β : Γ.ι → ℕ} {L : ∀ i, Matrix (Fin (P i).n) (Fin (P i).n) ℚ}

private theorem timed_candidateHat {ν : Γ.ι → ℕ} {x : ∀ i, Cand ℚ (P i).n} (h : Told Γ P a) (hν : PolyU Γ ν)
    (hx : Poly Γ x) (fit : ∀ i, (P i).RungFitting (ν i) (.inr (x i))) :
    Brisk Γ (fun _ => ⊤) fun i => candidateHat (P i) (ν i) (x i) := by
  refine .bind (timed_rootHat hν (by poly) (fun i => (fit i).1) fun i => (fit i).2)
    (.bind (.step _ (by poly)) (.tries (by poly [h.lg]) ?_))
  exact .bind (timed_drawV h.n.weaken⁺ (polyU_cand hx).weaken⁺ hν.weaken⁺ .var Poly.var.weaken) (by poly [Told.goodV])

variable (h : Input Γ P a d β L)
include h

private theorem timed_stepHat {ok : ∀ i, (stepSig ℚ (P i).n).Query → Prop}
    (hq : ∀ i q, ok i q → (P i).Askable q ∧ (P i).Fitting ((P i).prec (β i)) q) :
    Brisk (Γ.query (fun i => stepSig ℚ (P i).n) ok) (fun p => Common.askAns (P p.1).bd)
      fun p => stepHat (P p.1) ((P p.1).prec (β p.1)) (a p.1) p.2.1 := by
  refine .query_add (T := fun i => (P i).Coins) (ans := fun i => Common.askAns (P i).bd)
    (h := fun i => stepHat (P i) ((P i).prec (β i)) (a i)) ?_ ?_
  · exact timed_estimateHat h.toTold.weaken h.precision.weaken .var (fun p => (h.posed p.1).ok)
      fun p => (hq _ _ p.2.2).1
  · exact .inl (timed_pickHat h.toTold h.precision fun _ _ o => (hq _ _ o).2)

private theorem poly_numbers : Poly Γ fun i => (P i).numbers :=
  h.rs.toPoly.mk <| h.M.toPoly.mk <| h.eps.mk <| h.T.toPoly.mk <| h.s.toPoly.mk <| h.ah.mk h.g

/-- The numbers are read from their record. -/
private theorem Input.read (record : Poly Γ fun i => (P i).numbers) : Γ.After fun w => Input (Γ.on w) P a d β L := by
  have powers := record.snd.snd.snd
  have eps : Poly Γ fun i => (P i).eps := record.snd.snd.fst
  have inv : Poly Γ fun i => 2 ^ (P i).lg := (show Poly Γ fun i => (P i).eps.den by poly).congr fun _ => by
    simp [Par.eps]
  have counts := (PolyU.of_bd record.fst h.rs.bd).mk
    ((PolyU.of_bd record.snd.fst h.M.bd).mk (PolyU.of_bd inv h.inv.bd))
  have widths := (PolyU.of_bd powers.fst h.T.bd).mk (PolyU.of_bd powers.snd.fst h.s.bd)
  refine .next (counts.mk widths) fun w down unary => .now ?_
  have rates := powers.snd.snd.le down
  exact { h.le down with
    rs := unary.fst.fst, M := unary.fst.snd.fst, inv := unary.fst.snd.snd, T := unary.snd.fst, s := unary.snd.snd
    ah := rates.fst, g := rates.snd }

omit h in
/-- The precision is read from its record. -/
private theorem step_precision {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {k : ∀ i, ℕ → Alg (S i) Bool} (h : Input Γ P a d β L)
    (rest : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι}, Input Δ (fun j => P (φ j)) (fun j => a (φ j))
      (fun j => d (φ j)) (fun j => β (φ j)) (fun j => L (φ j)) →
        Brisk Δ (fun j => ans (φ j)) fun j => k (φ j) ((P (φ j)).prec (β (φ j)))) :
    Brisk Γ ans fun i => (Alg.step [9, 0] ((P i).prec (β i))).bind (k i) :=
  .step_share h.precision.toPoly fun recorded => .share (PolyU.of_bd recorded h.precision.bd.weaken) fun ν =>
    rest { h.le Ctx.Le.refl.ext.ext with precision := ν }

private theorem timed_fine_subst (hF : ∀ i, (P i).Fine) :
    Brisk Γ (fun i => Common.askAns (P i).bd) fun i =>
      (fine (L i) (d i)).subst (stepHat (P i) ((P i).prec (β i)) (a i)) := by
  have fits i := (h.posed i).fine_fits (hF i)
  have asks i := (fine_meets (est := (P i).estAns) (h.posed i).ok (hF i) (ratChoices_fine (ν := (P i).prec (β i)))
    (h.posed i).unit_re    (h.posed i).pos_re).asks
  exact (timed_fine h hF).subst (timed_stepHat h fun i q o => ⟨asks i q o, fits i q o⟩)
    (fun i q o => stepHat_sure q (fits i q o)) fun _ => stepHat_event

private theorem timed_fineHat (hF : ∀ i, (P i).Fine) :
    Brisk Γ (fun i => Common.askAns (P i).bd) fun i => fineHat (P i) (a i) (L i) (d i) (β i) := by
  have nodes : PolyU Γ fun i => (P i).J := h.lg -- `J = log₂(1/ε)`
  refine .step_share ((poly_numbers h).mk nodes.toPoly) fun record =>
    .share (PolyU.of_bd record.snd nodes.bd.weaken) fun nodes => ?_
  obtain ⟨w, prepared, -, h⟩ := Input.read { h.le Ctx.Le.refl.ext.ext with lg := nodes } record.fst.weaken
  exact .le (step_precision h fun h => timed_fine_subst h fun _ => hF _) prepared

private theorem timed_rungHat {ok : ∀ i, (rungSig ℚ (P i).n).Query → Prop}
    (hq : ∀ i q, ok i q → Sum.elim (P i).Askable (P i).Drawable q ∧ (P i).RungFitting ((P i).prec (β i)) q) :
    Brisk (Γ.query (fun i => rungSig ℚ (P i).n) ok) (fun p => Common.askAns (P p.1).bd)
      fun p => rungHat (P p.1) ((P p.1).prec (β p.1)) (a p.1) p.2.1 :=
  .query_add (S' := fun i => candSig ℚ (P i).n) (T := fun i => (P i).Coins) (ans := fun i => Common.askAns (P i).bd)
    (h := fun i => rungHat (P i) ((P i).prec (β i)) (a i)) (timed_stepHat h fun i q => hq i (.inl q))
    (.inl (timed_candidateHat h.toTold.weaken h.precision.weaken .var fun p => (hq _ (.inr _) p.2.2).2))

private theorem timed_coarse_subst (hC : ∀ i, (P i).Coarse) :
    Brisk Γ (fun i => Common.askAns (P i).bd) fun i =>
      (coarseText (L i) (d i)).subst (rungHat (P i) ((P i).prec (β i)) (a i)) := by
  have fits i := (h.posed i).coarseText_fits (hC i)
  have asks i := coarseText_asks (est := (P i).estAns) (a := candAns (P i) ((P i).prec (β i)))
    ((h.posed i).room.setting (hC i)) (h.posed i).unit_re (h.posed i).pos_re fun _ _ found v hv => (found v hv).1
  refine (timed_coarse h hC).subst (timed_rungHat h fun i q o => ⟨asks i q o, fits i q o⟩)
    (fun i q o => rungHat_sure q (fits i q o)) ?_
  rintro i (q | x)
  exacts [stepHat_event q, trivial]

private theorem timed_coarseHat (hC : ∀ i, (P i).Coarse) :
    Brisk Γ (fun i => Common.askAns (P i).bd) fun i => coarseHat (P i) (a i) (L i) (d i) (β i) := by
  refine .step_share ((poly_numbers h).mk (h.hh.toPoly.mk h.W.toPoly)) fun record => .share
    ((PolyU.of_bd record.snd.fst h.hh.bd.weaken).mk (PolyU.of_bd record.snd.snd h.W.bd.weaken)) fun unary => ?_
  obtain ⟨w, prepared, -, h⟩ :=
    Input.read { h.le Ctx.Le.refl.ext.ext with hh := unary.fst, W := unary.snd } record.fst.weaken
  exact .le (step_precision h fun h => timed_coarse_subst h fun _ => hC _) prepared

end

/-! ## The laws of the answers and of the output -/

section
variable {P : Par} {a d : ℚ} {β : ℕ} {L : Matrix (Fin P.n) (Fin P.n) ℚ}
  {𝒪 : Common.RandomFunction P.Asked fun _ => Bool} (h : P.Posed a β L d)
include h

omit h in
private theorem nonempty_answer (q : (rungSig ℚ P.n).Query) : Nonempty ((rungSig ℚ P.n).Answer q) := by
  rcases q with (_ | _ | _ | _ | _ | _ | _ | _) | _
  exacts [⟨(0 : ℚ)⟩, ⟨(0 : Matrix ..)⟩, ⟨(0 : Matrix ..)⟩, ⟨fun _ => 0⟩, ⟨.inl 0⟩, ⟨none⟩, ⟨(0 : ℚ)⟩, ⟨(0 : ℕ)⟩, ⟨none⟩]

omit h in
/-- The laws of the choices; the procedures toss coins and do not ask the oracle. -/
private noncomputable def pickLaw (P : Par) (ν : ℕ) (q) : PMF ((pickSig ℚ P.n).Answer q) :=
  have := nonempty_answer (.inl (.inr q))
  (pickHat P ν q).law .fair

omit h in
/-- The same for step 3 of Algorithm 7.11. -/
private noncomputable def thirdLaw (P : Par) (ν : ℕ) (x) : PMF ((candSig ℚ P.n).Answer x) :=
  (candidateHat P ν x).law .fair

omit h in
/-- A procedure that does not ask the oracle has the same law for all oracles. -/
private theorem eq_law {α : Type} [Nonempty α] {t : Alg coinSig α} {μ : PMF α}
    (dist : Alg.Dist (S := P.Coins) (Common.askLaws P.bd 𝒪.spec) t.inl μ) : μ = t.law .fair :=
  (Law.law_eq fun f => (wp_inl ..).symm.trans (dist f)).symm

/-- The procedures that answer the calls end, as they take polynomial time; so their answers have a law. -/
private theorem exists_dist_rungHat {q} (asks : Sum.elim P.Askable P.Drawable q) (fits : P.RungFitting (P.prec β) q) :
    ∃ μ, (rungHat P (P.prec β) a q).Dist (Common.askLaws P.bd 𝒪.spec) μ := by
  have input : Input (.of Unit) (fun _ => P) (fun _ => a) (fun _ => d) (fun _ => β) fun _ => L :=
    ⟨⟨⟨.un_const _, .un_const _, .un_const _, .un_const _, .const _, .const _, fun _ => h.sq, .un_const _⟩,
      .un_const _, .un_const _, .un_const _, .un_const _, .un_const _, .un_const _, .un_const _, .un_const _,
      .const _, .const _⟩, .const _, .const _, .un_const _, .un_const _, fun _ => h⟩
  obtain ⟨E, -, finite⟩ := (timed_rungHat input fun _ _ => id).events
  exact Common.exists_dist_ask (finite ⟨(), q, asks, fits⟩) 𝒪

private theorem approximates : ∀ q, Sum.elim P.Askable P.Drawable q → P.RungFitting (P.prec β) q →
    ∃ μ, (rungHat P (P.prec β) a q).Dist (Common.askLaws P.bd 𝒪.spec) μ ∧ P.ApproximatesRung (P.oracle 𝒪)
      (ratChoices P (P.prec β)) (pickLaw P (P.prec β)) (thirdLaw P (P.prec β)) q μ
  | .inl (.inl _), asks, _ =>
    have ⟨r, _, near, dist⟩ := estimateHat_dist h.ok h.sq (h.ok.le_prec β) asks
    ⟨_, dist, r, near, rfl⟩
  | .inl (.inr q), asks, fits =>
    have ⟨μ, dist⟩ := exists_dist_rungHat h asks fits
    have := nonempty_answer (.inl (.inr q))
    ⟨μ, dist, eq_law dist, fun a ha => rungHat_sure _ fits a (dist.below.out ha)⟩
  | .inr x, asks, fits => by
    obtain ⟨μ, dist⟩ := exists_dist_rungHat (𝒪 := 𝒪) h asks fits
    refine ⟨μ, dist, eq_law dist, fun v hv => (rungHat_sure _ fits _ (dist.below.out hv) v rfl).1,
      dist.below.pr_le (P := (· = none)) (by positivity) ?_⟩
    refine le_trans ?_ ((Alg.prob_mono fun o _ (e : o = none) good => good.2 asks e).trans (candidate_prob x))
    rw [rungHat, Alg.prob_def, wp_inl]
    exact candidateHat_le h.ok fits _

/-- The first machine stands in place of Algorithm 6.2. -/
theorem fineHat_inPlace (hF : P.Fine) : ∃ pick, ∀ 𝒪 : Common.RandomFunction P.Asked fun _ => Bool,
    ∃ K, AnsweredAs (fine L d) K (P.Approximates (P.oracle 𝒪) (ratChoices P (P.prec β)) pick) ∧
      AtMost (fine L d) (.fresh K) (2 ^ P.lg) ∧ ∃ μ, (fineHat P a L d β).Dist (Common.askLaws P.bd 𝒪.spec) μ ∧
        ∀ A, (fine L d).chance (.fresh K) A = μ.prob A :=
  ⟨pickLaw P (P.prec β), fun _ => exists_answered (h := stepHat P (P.prec β) a) (nonempty_answer <| .inl ·)
    (fun q o => stepHat_sure q (h.fine_fits hF q o))
    (fun q o => approximates h (.inl q) ((fine_meets h.ok hF ratChoices_fine h.unit_re h.pos_re).asks q o)
      (h.fine_fits hF q o)) (fine_events h hF)⟩

/-- The second machine stands in place of Algorithm 7.14. -/
theorem coarseHat_inPlace (hC : P.Coarse) : ∃ pick third, ∀ 𝒪 : Common.RandomFunction P.Asked fun _ => Bool,
    ∃ K, AnsweredAs (coarseText L d) K (P.ApproximatesRung (P.oracle 𝒪) (ratChoices P (P.prec β)) pick third) ∧
      AtMost (coarseText L d) (.fresh K) (2 ^ P.lg) ∧
        ∃ μ, (coarseHat P a L d β).Dist (Common.askLaws P.bd 𝒪.spec) μ ∧
          ∀ A, (coarseText L d).chance (.fresh K) A = μ.prob A :=
  have asks := coarseText_asks (est := P.estAns) (a := candAns P (P.prec β)) (h.room.setting hC) h.unit_re h.pos_re
    fun _ _ found v hv => (found v hv).1
  ⟨pickLaw P (P.prec β), thirdLaw P (P.prec β), fun _ => exists_answered (h := rungHat P (P.prec β) a) nonempty_answer
    (fun q o => rungHat_sure q (h.coarseText_fits hC q o))
    (fun q o => approximates h q (asks q o) (h.coarseText_fits hC q o)) (h.coarseText_events hC)⟩

end

/-- Proposition A.1 for Theorem 6.3: the assertions (a) and (b) hold for the text
`fineHat`, which is timed by `Brisk`; on the machine: `implements_fine`. -/
theorem implementation_fine :
    (∀ {P : Par} {a β L d} (𝒪 : Common.RandomFunction P.Asked fun _ => Bool), P.Posed a β L d → P.Fine →
      (minNormalizedDet (rowLat (re L)) ≤ d → (fineHat P a L d β).prob (Common.askLaws P.bd 𝒪.spec) (· ≠ true) ≤ 0.1) ∧
      (P.γ * d < minNormalizedDet (rowLat (re L)) → P.Good (P.oracle 𝒪) →
        (fineHat P a L d β).prob (Common.askLaws P.bd 𝒪.spec) (· ≠ false) ≤ 0.1)) ∧
    ∀ {Γ : Ctx} {P : Γ.ι → Par} {a d β L}, Input Γ P a d β L → (∀ i, (P i).Fine) →
      Brisk Γ (fun i => Common.askAns (P i).bd) fun i => fineHat (P i) (a i) (L i) (d i) (β i) := by
  refine ⟨fun 𝒪 h hF => ?_, timed_fineHat⟩
  obtain ⟨-, correct⟩ := thm_fine h.ok hF ratChoices_fine h.unit_re h.pos_re
  exact ⟨fun short => (fineHat_le h hF _).trans ((correct _).1 short),
    fun long good => (fineHat_le h hF _).trans ((correct _).2 long good)⟩

/-- Proposition A.1 for Theorem 7.15, in the same form; on the machine: `implements_coarse`. -/
theorem implementation_coarse :
    (∀ {P : Par} {a β L d} (𝒪 : Common.RandomFunction P.Asked fun _ => Bool), P.Posed a β L d → P.Coarse →
      (successiveMinimum (rowLat (re L)) 1 ≤ d →
        (coarseHat P a L d β).prob (Common.askLaws P.bd 𝒪.spec) (· ≠ true) ≤ 0.1) ∧
      (P.γ * d < minNormalizedDet (rowLat (re L)) → P.Good (P.oracle 𝒪) →
        (coarseHat P a L d β).prob (Common.askLaws P.bd 𝒪.spec) (· ≠ false) ≤ 0.2)) ∧
    ∀ {Γ : Ctx} {P : Γ.ι → Par} {a d β L}, Input Γ P a d β L → (∀ i, (P i).Coarse) →
      Brisk Γ (fun i => Common.askAns (P i).bd) fun i => coarseHat (P i) (a i) (L i) (d i) (β i) := by
  refine ⟨fun 𝒪 h hC => ?_, timed_coarseHat⟩
  obtain ⟨-, -, correct⟩ := thm_coarse (h.room.setting hC) h.unit_re h.pos_re
  exact ⟨fun short => (coarseHat_le h hC _).trans ((correct _).1 short),
    fun long good => (coarseHat_le h hC _).trans ((correct _).2 long good)⟩

end QL.P04
