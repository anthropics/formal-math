/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Lemmas.Three.Step
import QL.Text.Alg.Law.Chance
import QL.P02.Q.Step
import QL.P02.QKit
public import QL.P02.PartThree.Text
import QL.P02.PartThree.Problem
import QL.Quantum.Built.Tables
import QL.Num.Logs.Basic

/-! # Paper 2, Theorem 19.6 and Corollary 19.7 in the form of the trusted statements; their hypotheses can be met -/

public section

namespace QL.P02

open Alg Real Euclid End
open Common hiding AreIndependentLatticeVectors

/-! ## The exact algorithm -/

/-- PAPER. P02 Corollary 19.7, whose second claim is P03 Corollary 2.7; for Algorithm 19.5, with `C = c`; every `c ≥ 54`
is sufficiently large. -/
theorem shortVectorsOf {c : ℕ} (hc : 54 ≤ c) (d n l) (B : List (QVec d)) (s : ℝ) (Z) [Fintype Z] [DecidableEq Z]
    (U : Decoder B.length l Z) (h : Standing B n l) (hs : 0 < s) (hf : 1 - U.success (fam B) s ≤ 0.003) (hn : 16 ≤ n)
    (fine : Fine (fam B) l n (√2 / s)) :
    let μ := U.qsample (fam B) s (√2 / s)
    (∀ V' < linearSpan (latL B), 0.15 ≤ μ.prob {y | NewShort B n s V' y}) ∧ ∀ i ≤ B.length, ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      1 - ε ≤ (keepFrom B (.ask (S := onceSig B.length) ()) (2 * n / s ^ 2) i ⌈c * (i + log (1 / ε))⌉₊).chance
        (.fresh fun _ => μ) {U | Kept B n s i U} := by
  intro μ
  have near := U.nearQ_self (fam B) n s (√2 / s)
  refine ⟨fun V' => U.le_pr_short h.indep.isBasis h.rank_pos h.rank_le hn h.even hs hf fine near,
    fun i hi ε hε => ?_⟩
  let L : Laws (onceSig B.length) := .one fun _ => μ
  have log_pos : 0 < log (1 / ε) := log_pos (one_lt_one_div hε.1 hε.2)
  have runs : 54 * (i + log (1 / ε)) ≤ ⌈c * (i + log (1 / ε))⌉₊ :=
    le_trans (by gcongr; exact_mod_cast hc) (Nat.le_ceil _)
  refine le_chance (L := L) (fun _ _ => rfl) ?_ hε.1.le ?_
  · rw [keepFrom, keepShort]
    refine ne_top_of_le_ne_top ?_ (wp_forEach_le (T := 0) (L.good 0) (fun _ _ => True) trivial
      (fun _ _ _ _ _ _ _ _ => trivial) fun _ _ _ _ _ _ => ?_)
    · finiteness
    · exact (Laws.fn_le_const (L := L) (p := 0) (q := ()) (x := 0) fun _ _ => le_rfl).trans_eq (add_zero 0)
  · exact pr_keepShort_qsample (upper_laws L) h.indep h.rank_pos h.rank_le hn h.even U hs hf fine
      (Law.ask (S := onceSig B.length) (L := L) rfl) near (b := 2 * n / s ^ 2) rfl hi hε.1 hε.2 runs

/-! ## The finite-precision version -/

variable {G : Type} [Gates G]

namespace End.StepIn

variable (I : StepIn G)

/-- The numbers `r²` with `r ≥ 1/s` and (Discretization). -/
private def Wide (q : ℚ) : Prop := 1 / I.sq ≤ q ∧ Fine (fam I.B) I.l I.n √q

/-- `μ` is the law of the output of `t`, whose calls are answered with laws that are close to those of QSample for the
decoder `β`. -/
private def Made {γ : Type} (t : Alg (widthSig I.B.length) γ) (β : HBox I.C.inputQubits I.C.outputQubits)
    (μ : PMF (Option γ)) : Prop :=
  ∃ μ₀, (∃ ν : ℚ → PMF (Coefficients I.B.length),
    (∀ q, I.Wide q → (ν q).totalVariation ((boxDecoder β).qsample (fam I.B) I.s √q) ≤
    exp (-I.n) + 3 * 2⁻¹ ^ (2 * I.n)) ∧ t.Dist (.one (S := widthSig _) ν) μ₀) ∧ μ = μ₀.map some

end End.StepIn

section
variable {Γ : Ctx} {I : Γ.ι → StepIn G}

/-- The data of the quantum step are given. -/
private structure StepCtx (Γ : Ctx) (I : Γ.ι → StepIn G) : Prop where
  ok : (QCtx.of Γ).Ok
  hB : Poly Γ fun i => (I i).B
  hn : PolyU Γ fun i => (I i).n
  hl : PolyU Γ fun i => (I i).l
  hw : PolyU Γ fun i => (I i).w
  hs : Poly Γ fun i => (I i).sq
  fits : ∀ i, (I i).Ok

private theorem StepCtx.of_data (ok : (QCtx.of Γ).Ok) (h : Poly Γ fun i => (I i).data) (fits : ∀ i, (I i).Ok) :
    StepCtx Γ I :=
  ⟨ok, h.fst, .of_unary h.snd.fst, .of_unary h.snd.snd.fst, .of_unary h.snd.snd.snd.fst, h.snd.snd.snd.snd, fits⟩

/-- The calls of a text are answered by the finite-precision version of QSample, which reads the data of the basis from
`frame`. -/
private theorem StepCtx.realized_of [HMode] [Phase] [Among] [Turns] [Turns.Built] (h : StepCtx Γ I)
    (frame : Poly Γ fun i => dualFrame (I i).B)
    {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {t : ∀ i, Alg (End.widthSig (I i).B.length) (γ i)}
    (timed : ∀ {ans}, ShortAns Γ ans → Brisk Γ ans t) (asks : ∀ i, (t i).Asks ⊤ (I i).Wide) :
    Realized Γ (fun i => (I i).C.inputQubits) (fun i => (I i).C.outputQubits) (fun i => (I i).stepP (t i)) fun i =>
      (I i).Made (t i) := by
  have sample := does_qsample_of (Γ := Γ.ext (fun _ => ℚ) fun i => (I i).Wide) (B := fun x => (I x.1).B)
    (rq := fun x => x.2.1) (h.ok.extPar _ _) h.hB.weaken h.hs.weaken .var h.hn.weaken h.hl.weaken h.hw.weaken
    (fun x => (h.fits x.1).indep) (fun x => (h.fits x.1).rank_le) (fun x => (h.fits x.1).large)
    (fun x => (h.fits x.1).pos) (fun x => x.2.2.1) (fun x => x.2.2.2.grid x.2.2.1) frame.weaken
  obtain ⟨_, served⟩ := HDoes.AnswerUncounted.calling (S := fun i => End.widthSig (I i).B.length) (ans := fun _ => ⊤)
    (a := fun i => (I i).C.inputQubits) (o := fun i => (I i).C.outputQubits)
      (Q := fun i _ => qsampleP (I i).B (I i).n (I i).l (I i).sq)
    (L := fun i β q ν => ν.totalVariation ((boxDecoder β).qsample (fam (I i).B) (I i).s √q) ≤
      exp (-(I i).n) + 3 * 2⁻¹ ^ (2 * (I i).n))
    ⟨_, (sample.ofKind fun _ => And.left).imp (fun x _ _ near => near x.2.2.2) fun _ _ _ => trivial⟩ asks
      (fun _ => timed) fun _ _ => (0 : Coefficients _)
  exact ⟨_, (served.map (f := fun _ => some) (.some .var)).imp (fun _ _ _ => id) fun _ _ _ => trivial⟩

/-- These data are computed before the first call. -/
private theorem StepCtx.realized [HMode] [Phase] [Among] [Turns] [Turns.Built] (h : StepCtx Γ I)
    {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {t : ∀ i, Alg (End.widthSig (I i).B.length) (γ i)}
    (timed : ∀ {ans}, ShortAns Γ ans → Brisk Γ ans t) (asks : ∀ i, (t i).Asks ⊤ (I i).Wide) :
    Realized Γ (fun i => (I i).C.inputQubits) (fun i => (I i).C.outputQubits) (fun i => (I i).stepP (t i)) fun i =>
      (I i).Made (t i) := by
  have frame := poly_dualFrame (poly_gramL h.hB).matrix_inv fun i => (h.fits i).indep
  refine .share frame fun kept => StepCtx.realized_of ⟨h.ok.extPar .., h.hB.weaken, h.hn.weaken, h.hl.weaken,
    h.hw.weaken, h.hs.weaken, fun _ => h.fits _⟩ kept (fun {ans} short => ?_) fun _ => asks _
  refine (timed (ans := fun i => ans ⟨i, _, rfl⟩)
    (short.le (Ctx.Le.refl.cut (P := fun i y => y = dualFrame (I i).B) frame fun _ => rfl))).weaken.mono ?_
  rintro ⟨_, _, rfl⟩ _ _ answer
  exact answer

private theorem StepCtx.brisk_keep (h : StepCtx Γ I) {c N : Γ.ι → ℕ} (hc : Poly Γ c) (hN : PolyU Γ N) {ans}
    (short : ShortAns Γ ans) : Brisk Γ ans fun i => (I i).keep (c i) (N i) := by
  have row := (poly_rowsOf h.hB).rows.app (j := fun i => ⟨0, (h.fits i).rank_pos⟩)
    ((Poly.const (0 : ℕ)).of_enc fun _ => rfl)
  have hd : PolyU Γ fun i => (I i).d := row.enum_of_fun.enumCard.congr fun _ => by simp
  have width : Poly Γ fun i => 2 / (I i).sq := by poly
  exact brisk_keepShort ((short.ask width).bind (.pure (poly_xptQ hd.weaken h.hB.weaken .var))) (by poly) hc hN

end

namespace End.StepIn

variable {I : StepIn G} (ok : I.Ok) {β : HBox I.C.inputQubits I.C.outputQubits}

private theorem root_two_div : √((2 / I.sq : ℚ) : ℝ) = √2 / I.s := by
  push_cast
  exact sqrt_div zero_le_two _

/-- The outputs of the runs are independent. -/
private theorem Made.exists_pi {N : ℕ} {rq : Fin N → ℚ} {μ} (h : I.Made (I.runs rq) β μ) (wide : ∀ j, I.Wide (rq j)) :
    ∃ ν : Fin N → PMF (Coefficients I.B.length), μ = (PMF.pi ν).map some ∧
      ∀ j, (ν j).totalVariation ((boxDecoder β).qsample (fam I.B) I.s √(rq j)) ≤ exp (-I.n) + 3 * 2⁻¹ ^ (2 * I.n) := by
  obtain ⟨_, ⟨ν, close, dist⟩, rfl⟩ := h
  exact ⟨_, congrArg _ (dist.unique (.tab fun _ => .ask rfl)), fun j => close _ (wide j)⟩

private theorem success_eq [Gates.Matrices G] [Gates.Lawful G] (f : Form I.C) (wf : I.C.WellFormed) (E) :
    I.success f = (boxDecoder (f.box wf E)).success (fam I.B) I.s :=
  congrArg (decodingProbability _ _ _) (funext fun c => by rw [law_boxDecoder, f.law_box])

include ok

private theorem s_pos : 0 < I.s := sqrt_pos.2 (mod_cast ok.pos)

private theorem wide_two (fine : Fine (fam I.B) I.l I.n (√2 / I.s)) : I.Wide (2 / I.sq) :=
  ⟨by have := ok.pos; gcongr; norm_num, (root_two_div (I := I)).symm ▸ fine⟩

/-- Theorem 19.6 (b); the fourth error `2^(-2n)` of Appendix B.1 pays for the words. -/
private theorem tv_le {N : ℕ} {rq : Fin N → ℚ} (hN : 1 ≤ N) (wide : ∀ j, I.Wide (rq j)) {μ}
    (h : UpTo (2⁻¹ ^ (2 * I.n)) (I.Made (I.runs rq) β) μ) (hS : 0 < (boxDecoder β).success (fam I.B) I.s) :
    μ.totalVariation ((samples I.B fun j => √(rq j)).map some) ≤
      √(3 * (1 - (boxDecoder β).success (fam I.B) I.s) * N) + N * 2⁻¹ ^ I.n := by
  obtain ⟨_, made, words⟩ := h
  obtain ⟨ν, rfl, close⟩ := made.exists_pi wide
  have hr (j) : 1 / I.s ≤ √(rq j) := by logs [StepIn.s, (wide j).1, ok.pos]
  have exact := (boxDecoder β).tv_runs_add_le ok.indep.isBasis ok.rank_pos ok.rank_le ok.large ok.even (s_pos ok) hS hr
    fun j => (wide j).2
  have finite := (boxDecoder β).tv_pi_runs_le (r := fun j => √(rq j)) close
  have one_le : (1 : ℝ) * 2⁻¹ ^ (2 * I.n) ≤ N * 2⁻¹ ^ (2 * I.n) := by logs
  linarith [PMF.tv_triangle μ ((PMF.pi ν).map some) ((samples I.B fun j => √(rq j)).map some),
    (PMF.pi ν).tv_map_le (samples I.B fun j => √(rq j)) some,
    PMF.tv_triangle (PMF.pi ν) ((boxDecoder β).runs (fam I.B) I.s fun j => √(rq j)) (samples I.B fun j => √(rq j))]

variable (hn : 16 ≤ I.n) (fine : Fine (fam I.B) I.l I.n (√2 / I.s))
  (hf : 1 - (boxDecoder β).success (fam I.B) I.s ≤ 0.003)
include hn fine hf

/-- Corollary 19.7, first claim. -/
private theorem likely_new {V'} (hV : V' < linearSpan (latL I.B)) {μ}
    (h : UpTo (2⁻¹ ^ (2 * I.n)) (I.Made (I.runs ![2 / I.sq]) β) μ) :
    Likely 0.15 (fun y : Fin 1 → _ => NewShort I.B I.n I.s V' (y 0)) μ := by
  obtain ⟨_, made, words⟩ := h
  obtain ⟨ν, rfl, close⟩ := made.exists_pi (Fin.forall_fin_one.2 (wide_two ok fine))
  let first (o : Option (Fin 1 → Coefficients I.B.length)) : Coefficients I.B.length := o.elim 0 (· 0)
  have one_run : (μ.map first).totalVariation (ν 0) ≤ 2⁻¹ ^ (2 * I.n) := by
    have := (PMF.tv_map_le _ _ first).trans words
    rwa [PMF.map_comp, show first ∘ some = (· 0) from rfl, PMF.map_pi_apply] at this
  have near : (boxDecoder β).NearQ (fam I.B) I.n I.s (√2 / I.s) (μ.map first) := by
    have exact := close 0
    rw [Matrix.cons_val_zero, root_two_div] at exact
    exact (PMF.tv_triangle _ (ν 0) _).trans (by linarith)
  have likely :=
    (boxDecoder β).le_pr_short ok.indep.isBasis ok.rank_pos ok.rank_le hn ok.even (s_pos ok) hf fine near hV
  rw [PMF.pr_map] at likely
  refine likely.trans (PMF.pr_mono _ ?_)
  rintro (_ | y) new
  exacts [absurd (by simp [first, latticePoint_apply]) new.1, ⟨y, rfl, new⟩]

/-- Corollary 19.7, second claim; for `i = 0` there is nothing to find. -/
private theorem Made.wrong_le {i N : ℕ} (hi : i ≤ I.B.length) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hN : 0 < i → 54 * (i + log (1 / ε)) ≤ N) {μ} (h : I.Made (I.keep i N) β μ) :
    μ.prob {o | ¬∃ U ∈ o, Kept I.B I.n I.s i U} ≤ ε := by
  obtain ⟨_, ⟨ν, close, dist⟩, rfl⟩ := h
  let L : Laws (widthSig I.B.length) := .one ν
  refine (dist.map some).below.pr_le hε.1.le ((prob_bind_pure _).trans_le
    ((prob_mono (Q := (¬Kept I.B I.n I.s i ·)) fun U _ => by simp).trans ?_))
  obtain rfl | i_pos := i.eq_zero_or_pos
  · refine (prob_eq_zero fun U out wrong => wrong ?_).trans_le zero_le
    obtain ⟨indep, empty, -⟩ := sure_keepShort (P := ⊤) (fun _ _ => trivial) _ _ _ U out
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 empty)
    exact ⟨rfl, indep, nofun⟩
  have near : (boxDecoder β).NearQ (fam I.B) I.n I.s (√2 / I.s) (ν (2 / I.sq)) :=
    Decoder.nearQ_of_le (root_two_div (I := I) ▸ close _ (wide_two ok fine))
  exact pr_keepShort_qsample (upper_laws L) ok.indep ok.rank_pos ok.rank_le hn ok.even _ (s_pos ok) hf fine
    (Law.ask (S := widthSig _) (L := L) rfl) near (by simp [sq_sqrt (Rat.cast_nonneg.2 ok.pos.le)]) hi
    hε.1 hε.2 (hN i_pos)

end End.StepIn

variable (G) in
/-- The inputs of the program for the runs. -/
private structure RunsIn : Type where
  I : StepIn G
  N : ℕ
  rq : Fin N → ℚ
  ok : I.Ok
  wide : ∀ j, I.Wide (rq j)

variable (G) in
/-- The inputs of the program for the procedure of Corollary 19.7. -/
private structure KeepIn : Type where
  I : StepIn G
  (i N : ℕ)
  ok : I.Ok
  wide : I.Wide (2 / I.sq)

/-- The end of Appendix B.1, on the machine: Theorem 19.6 (b) and Corollary 19.7 with finite precision, over every set
of gates `𝒢` that a kit describes. -/
theorem exists_finiteStep (kit : Kit) (𝒢 : GateSet) (fits : kit.Fits 𝒢) :
    ∃ᵈ (s : MadeBoxAfter) (s' : MadeBoxAfter), FiniteStep 𝒢.Gate s.prog s'.prog 54 := by
  obtain ⟨letters, equipped, τ, W, worded⟩ := fits.turned
  let Γ := boxCtx (fun _ : RunsIn 𝒢.Gate => 0) (fun z => (z.I.data, z.rq)) (·.I.C)
  obtain ⟨ok, -, hx, -, -⟩ : BoxGiven Γ _ _ _ := boxCtx_given
  have given : StepCtx Γ (·.I) := .of_data ok hx.fst (·.ok)
  obtain ⟨Q, runs⟩ := Realized.exists_prog_loss worded (A := fun _ z => z.I.stepP (z.I.runs z.rq))
    (given.realized (t := fun z => z.I.runs z.rq)
      (fun short => .tab hx.snd.enum_of_fun ((short.le Ctx.Le.refl.ext).ask (hx.snd.weaken.app .var))) fun z =>
        .tab fun j => .ask (z.wide j)) (·.ok.wf) ((Poly.un_const 2).un_mul given.hn)
  let Γ' := boxCtx (fun z : KeepIn 𝒢.Gate => z.N) (fun z => (z.I.data, z.i, z.N)) (·.I.C)
  obtain ⟨ok', hN, hx', -, -⟩ : BoxGiven Γ' _ _ _ := boxCtx_given
  have given' : StepCtx Γ' (·.I) := .of_data ok' hx'.fst (·.ok)
  obtain ⟨Q', keep⟩ := Realized.exists_prog_loss worded (A := fun _ z => z.I.stepP (z.I.keep z.i z.N))
    (given'.realized (given'.brisk_keep hx'.snd.fst hN)
      fun z => asks_keepShort (.bind (.ask z.wide) fun _ _ => .pure) _ _ _) (·.ok.wf)
        (hN.un_add (.const (UnaryNumber.mk 2)))
  have loss_le {C : Common.QuantumCircuit 𝒢.Gate} (f : Form C) {L : ℕ} {γ P} {μ : PMF γ}
      (h : UpTo (f.loss (2⁻¹ ^ L)) P μ) :
      UpTo (2⁻¹ ^ L) P μ := h.imp fun _ => .imp_right (·.trans (f.loss_le (by positivity)))
  refine ⟨Q, Q', inferInstance, inferInstance, ⟨τ, .machine⟩, inferInstance, fun I f N rq fit hN wide => ?_,
    fun I f fit hn fine => ⟨fun hf V' hV => ?_, fun i hi N => ?_⟩⟩
  · obtain ⟨obeys, law⟩ := runs ⟨I, N, rq, fit, wide⟩
    refine ⟨obeys, law f _ fun E μ near => ⟨?_, ?_⟩⟩
    · obtain ⟨_, made, words⟩ := near
      obtain ⟨ν, rfl, -⟩ := StepIn.Made.exists_pi made wide
      exact ⟨ν, words⟩
    · rw [StepIn.success_eq f fit.wf E]
      exact StepIn.tv_le fit hN wide (loss_le f near)
  · exact (runs ⟨I, 1, _, fit, Fin.forall_fin_one.2 (StepIn.wide_two fit fine)⟩).2 f _ fun E μ near =>
      StepIn.likely_new fit hn fine (StepIn.success_eq f fit.wf E ▸ hf) hV (loss_le f near)
  · obtain ⟨obeys, law⟩ := keep ⟨I, i, N, fit, StepIn.wide_two fit fine⟩
    refine ⟨obeys, fun hf ε hε hN => law f _ fun E μ near => ⟨?_, fun more => ?_⟩⟩
    all_goals
      have wrong {e} := StepIn.Made.wrong_le fit hn fine (StepIn.success_eq f fit.wf E ▸ hf) hi (N := N) (ε := e)
    · obtain ⟨ν, made, words⟩ := near
      rw [sub_sub]
      exact likely_of_pr_le ((μ.pr_le_add_tv ν _).trans (add_le_add (wrong hε (fun _ => mod_cast hN) made) words))
    · refine (loss_le f near).likely ((half_pow_add_two N).trans (by logs)) fun _ made =>
        wrong ⟨by linarith [hε.1], by linarith [hε.2]⟩ (fun i_pos => ?_) made
      push_cast at more
      logs

/-! ## The hypotheses can be met -/

open Ket Matrix

variable {d n : ℕ} {B : List (QVec d)}

/-- There are a width and a fine grid for which the coefficients of the error vector lie in `(-R/2, R/2)` with
probability at least `0.997`. -/
private theorem exists_scale_fine (h : Indep B) (rank : B.length ≤ n) (hn : 16 ≤ n) : ∃ (s : ℚ) (l : ℕ), (0 : ℝ) < s ∧
    1 ≤ l ∧ Fine (fam B) l n (√2 / s) ∧ 0.997 ≤ (gridGaussian (fam B) l s).prob {e | ∀ j, 2 * |e j| < 2 ^ l} := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun j => ‖fam B j‖
  obtain ⟨M', hM'⟩ := Finite.exists_le fun j => ‖dualFamily (fam B) j‖
  obtain ⟨s, s_pos, s_lt⟩ := exists_rat_btwn (show 0 < 1 / (2 * √n * (|M| + 1)) by positivity)
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (4 * √n * (√2 / s) * M') (one_lt_two (α := ℝ))
  refine ⟨s, l + 1, s_pos, l.succ_pos, fun j => ?_, ?_⟩
  · calc 4 * √n * (√2 / s) * ‖dualFamily (fam B) j‖ ≤ 4 * √n * (√2 / s) * M' := by gcongr; exact hM' j
      _ ≤ 2 ^ (l + 1) := by logs
  have tail := (h.isBasis.grid (l + 1)).pr_xLaw_tail s_pos rank Step.inv_sqrt_two_pi_lt_one.le
  have tail_le : tailFn 1 ^ n ≤ 0.003 :=
    (pow_le_pow_left₀ (tailFn_nonneg zero_le_one) tailFn_one_lt.le n).trans (by logs)
  simp only [xLaw_grid, latPoint_grid] at tail
  have short := (gridGaussian (fam B) (l + 1) s).pr_compl {e | 1 * √n * s ≤ ‖gridPoint (fam B) (l + 1) e‖}
  refine le_trans (by linarith)
    (PMF.pr_mono (A := {e | 1 * √n * s ≤ ‖gridPoint (fam B) (l + 1) e‖}ᶜ) _ fun e he j => ?_)
  have coefficient : inner ℝ (gridPoint (fam B) (l + 1) e) (fam B j) = e j / 2 ^ (l + 1) := by
    simp [gridPoint, sum_inner, real_inner_smul_left, inner_dualFamily h.isBasis.indep]
  have half : |(e j : ℝ) / 2 ^ (l + 1)| < 1 / 2 :=
    calc _ ≤ ‖gridPoint (fam B) (l + 1) e‖ * ‖fam B j‖ := coefficient ▸ abs_real_inner_le_norm ..
      _ ≤ 1 * √n * s * (|M| + 1) := by
        gcongr
        exacts [le_of_not_ge he, by linarith [hM j, le_abs_self M]]
      _ < 1 / 2 := by logs
  rw [abs_div, abs_of_pos (a := (2 : ℝ) ^ (l + 1)) (by positivity), div_lt_div_iff₀ (by positivity) two_pos] at half
  exact_mod_cast (show 2 * |(e j : ℝ)| < 2 ^ (l + 1) by linarith)

private theorem le_succProb {l : ℕ} {s : ℝ} {κ : Coset B.length l → PMF (Coefficients B.length)}
    (hκ : ∀ e, (∀ j, 2 * |e j| < 2 ^ l) → κ (residueOf (2 ^ l) e) = .pure e) :
    (gridGaussian (fam B) l s).prob {e | ∀ j, 2 * |e j| < 2 ^ l} ≤ decodingProbability (fam B) l s κ := by
  rw [← PMF.ex_indicator_one]
  refine PMF.ex_le_ex fun e _ => Set.indicator_apply_le' (fun he => ?_) fun _ => PMF.real_nonneg ..
  simp [hκ e he, PMF.real]

/-- GUARD. For every basis there are a width, a grid and a decoder as in Corollary 19.7 of paper 2. -/
theorem exists_good_decoder (h : Indep B) (ne : 1 ≤ B.length) (rank : B.length ≤ n) (hn : 16 ≤ n) :
    ∃ (s : ℝ) (l N : ℕ) (U : Decoder B.length l (Fin N)), Standing B n l ∧ 0 < s ∧
      1 - U.success (fam B) s ≤ 0.003 ∧ Fine (fam B) l n (√2 / s) := by
  obtain ⟨s, l, pos, even, fine, short⟩ := exists_scale_fine h rank hn
  obtain ⟨N, U, law⟩ := exists_decoder (fun c : Coset B.length l => .pure (QS.centeredCoset c)) (by simp)
  have success := le_succProb (s := s) (κ := U.law) fun e he => by simp only [law, QS.cent_red he]
  exact ⟨_, l, N, U, ⟨h, ne, rank, by omega, even⟩, pos, by rw [Decoder.success]; linarith, fine⟩

/-- GUARD. The same with a circuit over a standard set of gates. -/
theorem exists_stepIn {𝒢 : GateSet} (std : 𝒢.Standard) (h : Indep B) (ne : 1 ≤ B.length) (rank : B.length ≤ n)
    (hn : 16 ≤ n) : ∃ I : StepIn 𝒢.Gate, (⟨I.d, I.B⟩ : Σ d, List (QVec d)) = ⟨d, B⟩ ∧ I.n = n ∧ I.Ok ∧ I.C.Unitary ∧
      Fine (fam I.B) I.l I.n (√2 / I.s) ∧ 1 - I.success .given ≤ 0.003 := by
  obtain ⟨s, l, pos, even, fine, short⟩ := exists_scale_fine h rank hn
  rw [show (s : ℝ) = √((s ^ 2 : ℚ) : ℝ) by push_cast; exact (sqrt_sq pos.le).symm] at fine short
  have := std.kitted
  obtain ⟨work, steps, wf, unitary, law⟩ := Gates.Tabular.exists_law (G := 𝒢.Gate) (a := B.length * l) fun x =>
    coefBits l (QS.centeredCoset (vecOfBits B.length l _ x))
  let I : StepIn 𝒢.Gate := ⟨d, n, l, l, B, s ^ 2, work, steps⟩
  have success : _ ≤ I.success .given := le_succProb fun e he => by
    rw [Form.law, law, PMF.pure_map, vecOfBits_vecBits le_rfl, QS.cent_red he, coefOf_coefBits he]
  exact ⟨I, rfl, rfl, ⟨⟨h, ne, rank, hn.trans' (by norm_num), even⟩, pow_pos (mod_cast pos) 2, wf⟩, unitary, fine,
    by linarith⟩

/-- Every basis of rank at least `8` belongs to an instance of Problem 23.2, with a deterministic algorithm. -/
theorem exists_decodes (h : Indep B) (rank : 8 ≤ B.length) :
    ∃ (s : ℚ) (l : ℕ) (f : Coset B.length l → Coefficients B.length),
    Decodes (rowsOf B)ᵀ s l fun x => .pure (some (f x)) := by
  obtain ⟨s, l, pos, -, fine, short⟩ := exists_scale_fine (n := 2 * B.length) h (by omega) (by omega)
  have success := le_succProb (s := s) (κ := fun c : Coset B.length l => .pure (QS.centeredCoset c)) fun e he => by
    rw [QS.cent_red he]
  suffices finer : ∀ j, 6 * √B.length * ‖dualFamily (fam B) j‖ / s ≤ 2 ^ l from
    ⟨s, l, QS.centeredCoset, by simpa only [PMF.pure_map] using decodes h (mod_cast pos) finer (short.trans success)⟩
  refine fun j => le_trans ?_ (fine j)
  calc _ = 6 * √B.length / s * ‖dualFamily (fam B) j‖ := by ring
    _ ≤ 4 * (√2 * √2) * √B.length / s * ‖dualFamily (fam B) j‖ := by
        rw [mul_self_sqrt zero_le_two]
        gcongr
        norm_num
    _ = _ := by
        rw [Nat.cast_mul, Nat.cast_ofNat, sqrt_mul zero_le_two]
        ring

/-- GUARD. `Decoder.transformed`, the state that is measured in step 3 of Algorithm 19.5, is a unit vector. -/
theorem Decoder.hasSum_transformed {k l : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] (D : Decoder k l Z)
    {ψ : Coefficients k → ℂ} (h : HasSum (fun e => ‖ψ e‖ ^ 2) 1) (x₀ : Coefficients k) :
    HasSum (fun x => ‖D.transformed ψ x₀ x‖ ^ 2) 1 := by
  have unit := D.norm_uncompute x₀ (L2.norm_eq_one (f := .mk ψ h.summable) h)
  have total := lp.hasSum_norm_sq (Decoder.fourier k l Z ((D.shift x₀).uncompute (.mk ψ h.summable)))
  rw [unit, one_pow] at total
  exact total

end QL.P02
