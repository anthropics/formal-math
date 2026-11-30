/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.PartFour
public import QL.P01.Ideal.Long
public import QL.Close.Letters.Close
import QL.Run.Texts.Hosted
public import QL.P01.PartOneEnd
public import QL.Given.Programs.Clock
import QL.P01.LongCircuits.Draws
import QL.P01.Part1.Transfer
import QL.Text.Alg.Runs.History
import QL.Close.Short.FP
import QL.P01.Sampler.Sizes
public import QL.P01.Trace.Deviation
import QL.Poly.Tactic.Reuse.Hold
import QL.Text.Alg.Law.Weights

/-! # The steps of Part 4 as trusted statements: Lemma 29.8 (b), Proposition 30.1, Lemma 30.2, Proposition 30.4, and the
numbers of executions in the proof of Theorem 26.3 -/

public section

namespace QL

open Matrix Alg Long Sampler

namespace IntLat

/-! ## Proposition 30.1 -/

/-- Proposition 30.1 on the machine: the output and the executions. -/
theorem prop_secondShape : ∃ᵈ (P : Source) (C : ℕ), SecondShapeRuns P.prog C := by
  obtain ⟨implements, executions, steps⟩ := NumberFields.short_dual_vectors
  obtain ⟨t, ht⟩ := exists_server
  let ι := {q : NumberFields.ShapeQuery // q.Valid}
  have query := Poly.given (x := fun q : ι => q.1)
  have hm := NumberFields.ShapeQuery.polyU_m query
  have asks (q : ι) := (executions _ q.2).asks
  let size (q : ι) : ℝ := Sieve.parN (q.1.m + 1) (145 * q.1.m ^ 2) + 1
  have timed := ht.served.subst (M' := size) (W' := size) (ans₀ := ⊤) (fun _ _ _ _ => trivial)
    (fun _ => steps query) (pbd_events_shape hm (NumberFields.ShapeQuery.poly_ε query))
    (fun q => ((executions _ q.2).cost ..).trans_eq (by simp [one_add_one_eq_two])) (.const 1)
    (fun q => (asks q).mono fun _ ⟨e, valid⟩ => ⟨valid, by simp [e, size, NumberFields.ShapeQuery.draw, formDraw]⟩)
    (cut_draws hm.bd fun q => (asks q).mono fun _ o => o.1 ▸ le_rfl)
  have gauge := gauge_copies_decoder hm _ same_rank
  obtain ⟨P, C, books, H⟩ := Program.exists_runsGiven ht.answersOn timed gauge gauge fun _ => le_rfl
  refine ⟨P, C, books, fun q hm ok => ?_⟩
  obtain ⟨_, count, calls, _⟩ := executions _ (ok.valid hm)
  exact ⟨(H ⟨q, ok.valid hm⟩ C le_rfl).imp fun _ below => Program.succeeds_of_below below (mod_cast ok.eps.1.le)
    (ht.refinesTop.sure_subst (implements.sure _ (ok.valid hm)))
    ((ht.refinesTop.prob_subst ((asks ⟨q, ok.valid hm⟩).mono fun _ o => o.2) _).trans
      (implements.prob _ (ok.valid hm))), count ▸ calls⟩

/-- PAPER. For the further steps in Proposition 30.1 and Lemma 30.2, not printed: what the measured register of the
circuit of Proposition 7.3 can hold is a short answer. -/
theorem bitlen_fits_le (x : Draw) (y : Fin x.m → ℤ) (fits : x.Fits (leafCount x) y) :
    leafCount y ≤ (leafCount x + 2) ^ 3 :=
  fits.leafCount_le le_rfl

/-- Short answers exist. -/
theorem exists_drawAns {c : ℕ} (hc : 1 ≤ c) (x : Draw) : ∃ y, drawAns c x y := by
  refine ⟨fun i => (x.c i).num, ?_⟩
  calc leafCount (fun i => (x.c i).num) ≤ leafCount x.c * 1 := leafCount_fun_le_mul fun i => by simp [leafCount_rat]
    _ ≤ leafCount x + 2 := by
      simp only [leafCount, enc, BinaryTree.size]
      omega
    _ ≤ _ := Nat.le_self_pow (by omega) _

private instance : Enc.Injective Draw := ⟨fun ⟨m, G, H, X, c, s, ε⟩ ⟨m', G', H', X', c', s', ε'⟩ h => by
  obtain rfl : m = m' := congrArg UnaryNumber.n (Enc.Injective.inj (BinaryTree.cons.inj h).1)
  obtain ⟨⟩ : (G, H, X, c, s, ε) = (G', H', X', c', s', ε') := Enc.Injective.inj (BinaryTree.cons.inj h).2
  rfl⟩

/-- The further steps of Proposition 30.1 on the machine. -/
theorem secondShape_steps : ∃ᵈ s : Tape.Source × ℕ, SecondShapeSteps (Common.asker s) := by
  obtain ⟨-, executions, -⟩ := NumberFields.short_dual_vectors
  let ι := {q : NumberFields.ShapeQuery // q.Valid}
  let S := Common.askSig Draw fun x => Fin x.m → ℤ
  let Γ := Common.untoldCtx (fun p : ι × ℕ => 0 + p.2) fun p => p.1.1
  have given : Γ.Le (.given fun q : ι => q.1) (·.1) := .of_sz .inp (PBd.sz.of_le fun _ => Nat.le_add_left ..)
  have query : Poly Γ (·.1.1) := (Poly.given (x := fun q : ι => q.1)).le given
  have longest : PBd Γ (·.2) := Common.pbd_untold.of_le fun _ => Nat.le_add_left ..
  let short (b : ℕ) : AllowedAnswers drawSig := fun _ y => leafCount y ≤ b
  let heard (b : ℕ) : AllowedAnswers S := fun x o => ∀ y ∈ o, short b x y
  have steps : Brisk Γ (fun p => short p.2) fun p => p.1.1.alg :=
    (NumberFields.ShapeQuery.feas_alg query (.of_le longest fun _ _ => id)).brisk
      ⟨_, pbd_events_shape (NumberFields.ShapeQuery.polyU_m query) (NumberFields.ShapeQuery.poly_ε query),
        fun p => ((executions _ p.1.2).cost ..).trans_eq (by simp [one_add_one_eq_two])⟩
  have call {P} : Brisk (Γ.ext (fun _ => Draw) P) (fun p => heard p.1.2) fun p => .ask (S := S) p.2.1 :=
    .ask Poly.var (Small.of_le longest.weaken fun _ _ => id).option
  have _ : InterfaceCode.Inj drawSig := ⟨Enc.Injective.inj (α := Draw)⟩
  have fast : Brisk Γ (fun p => heard p.2) fun p => p.1.1.alg.attempted (.ask (S := S)) :=
    steps.attempted (pace := .brisk) (S' := fun _ => S) (u := fun _ => .ask (S := S)) call (fun _ _ _ _ => id)
      fun _ _ => by trivial
  have asked : Poly (Γ.all fun _ => Draw) (·.2.1) := .var
  have rank : PolyU (Γ.all fun _ => Draw) (·.2.1.m) := by poly
  obtain ⟨s, closes⟩ := Common.exists_converser (ans := fun _ => heard) (u := fun _ => 0) (x := fun q : ι => q.1)
    (t := fun q => q.1.alg.attempted (.ask (S := S))) fast (.pi (.fin rank) .int)
    (fun _ _ _ le _ _ h y hy => (h y hy).trans le) fun _ _ => nofun
  exact ⟨s, fun q hm ok => (closes ⟨q, ok.valid hm⟩ 1 _ (by simp)
    fun _ _ _ _ _ _ _ brief y hy => (leafCount_le_length_bitsOf y).trans (brief y hy)).1⟩

end IntLat

namespace NumberFields

open Module

/-! ## Lemma 29.8 (b) -/

/-- Lemma 29.8 (b) on the machine. -/
theorem lem_inner : ∃ᵈ (s : Machine.Source) (C : ℕ), LemInner s.plain C := by
  obtain ⟨_, prepared, -, known, hη⟩ := known_of_tables InnerInp.toFieldInp (·.η)
  have steps : Brisk (.given InnerInp.data) (S := fun _ => noInterface) (fun _ => ⊤) fun x => approxText x.K x.η :=
    (@feas_approxText _ _ _ _ _ _ _ known.one .brisk _ _ _ known.enum hη).le prepared
  obtain ⟨s, C, runs⟩ := steps.exists_fp fun _ => sure_approxText
  obtain ⟨time, executes⟩ := runs C le_rfl
  refine ⟨s, C, _, time, fun x => ?_⟩
  have near := nearOne_approxOne (K := x.K) x.pos (eq_conjCount x.c ▸ x.le)
  refine ⟨executes x, fun c => ⟨inV_embV.1 near.inV c, fun σ => ?_⟩,
    fun hk => approxOne_of_unique (eq_conjCount x.c ▸ hk)⟩
  simpa only [RealAlgebra.ev_emb, Conjugation.ev_ind] using near.near c σ

/-! ## Families of matrices after the field -/

namespace FieldInp.Known

variable {Γ : Ctx} {F : Γ.ι → FieldInp} (h : Known Γ F)
include h

/-- The number of a complex conjugation. -/
private theorem index : Poly (Γ.all fun i => Conjugation (F i).K) fun p => (F p.1).c.symm p.2.1 := by
  have graph : Poly Γ fun i => (List.finRange (F i).k).map fun a => ((F i).c a, a) := by poly [h.k, h.conj]
  have table : Poly Γ fun i c => (F i).c.symm c := Poly.pairs.1 (graph.congr fun i => by simp [Enumeration.list])
  poly

/-- The block of rows for a complex conjugation. -/
private theorem block {α : Γ.ι → Type} [∀ i, Enc (α i)] {A : ∀ i, Fin ((F i).k * (F i).n) → α i} (hA : Poly Γ A) :
    Poly (Γ.all fun i => Conjugation (F i).K) fun p l => A p.1 ((F p.1).row p.2.1 l) :=
  h.index.share fun index => .lam (.fin h.n.weaken.weaken)
    (hA.weaken.weaken.weaken.app (Poly.var.nat_add (h.n.toPoly.weaken.weaken.nat_mul index).weaken))

private theorem posQuery {r : ∀ i, Matrix (Fin (F i).k) (Fin 1) ℤ} {m : ∀ i, Conjugation (F i).K → Fin ((F i).n + 1)}
    {B G α} (hr : Poly Γ r) (ranks : ∀ i a, r i a 0 = m i ((F i).c a)) (hB : Poly Γ B) (hG : Poly Γ G) (hα : Poly Γ α) :
    Poly Γ fun i => (F i).posQuery (m i) (B i) (G i) (α i) := by
  obtain ⟨hn, hk, one, conj⟩ := h
  refine (rows ⟨hn, hk, one, conj⟩ (hk.un_mul hn).bd hB).share ?_
  keep elements
  have h : Known Γ F := ⟨hn, hk, one, conj⟩
  let Δ := Γ.all fun i => Conjugation (F i).K
  have rank : PolyU Δ fun p => m p.1 p.2.1 :=
    .of_bd ((hr.weaken.mapp h.index (.const 0)).int_toNat.congr fun p => by simp [ranks])
      (h.n.bd.weaken.of_le fun p : Δ.ι => (m p.1 p.2.1).is_le)
  have cut {β : Δ.ι → Type} [∀ p, Enc (β p)] {v : ∀ p, Fin (F p.1).n → β p} (hv : Poly Δ v) :
      Poly Δ fun p (l : Fin (m p.1 p.2.1)) => v p (l.castLE (m p.1 p.2.1).is_le) :=
    .lam (.fin rank) (hv.weaken.app (.fin_mk Poly.var.fin_val))
  have basis := cut (h.block elements)
  have rows := cut (h.block hG.rows)
  have form : Poly Δ fun p => ((F p.1).posQuery (m p.1) (B p.1) (G p.1) (α p.1)).P p.2.1 |>.G :=
    .matrix_ext (.fin rank) (.fin rank) ((rows.weaken.app Poly.var.fst).app (.fin_mk Poly.var.snd.fin_val))
  exact poly_posQuery h.one (.lam h.enum (poly_piece basis form (by poly))) hα

/-- The ideals that the blocks generate. -/
private theorem ideals {A : ∀ i, Fin ((F i).k * (F i).n) → (F i).K} (hA : Poly Γ A) :
    Poly Γ fun i c => spanIdeal fun l => A i ((F i).row c l) :=
  hA.share fun hA => .lam h.enum.weaken (poly_spanIdeal h.one.weaken.weaken (h.weaken.block hA))

/-- The family `ω`, by Lemma 29.8 (b). -/
private theorem inner : Poly Γ fun i => omega (F i).K :=
  have conj := h.enum
  have steps : Feas Γ (fun _ => ⊤) fun i => (F i).inner (S := noInterface) := feas_approxText h.one conj (by poly)
  steps.poly_of_silent (fun _ => id) (.const 0) (fun _ => (plain_approxText.wp ..).trans_le (by simp))
    fun _ => sure_approxText

end FieldInp.Known

/-- ONE Las Vegas program computes `ω`, executes `t ω`, which makes `E poly` executions and rounds on average, and
writes `(T, θ)`. -/
private theorem exists_writesScaled {ι : Type} {F : ι → FieldInp} {ρ : ι → Type} [∀ i, Enc (ρ i)] {rest : ∀ i, ρ i}
    {t : ∀ i, (Conjugation (F i).K → (F i).K) → Alg Part1 (Scaled (F i).K)}
    {w} (prepared : (Ctx.given fun i => ((F i).x, rest i)).Le (.on _ w) fun i => i)
    (known : FieldInp.Known ((Ctx.given fun i => ((F i).x, rest i)).on w) F)
    (feas : ∀ c, Feas ((Ctx.given fun i => ((F i).x, rest i)).on w) (fun _ => part1Bits c)
      fun i => (F i).inner.bind (t i))
    (asks : ∀ i, (t i (omega (F i).K)).Asks part1Ans (Part1.Ok (F i).n)) {E p : ι → ℕ}
    (hp : PBd (.given fun i => ((F i).x, rest i)) p) (pos : ∀ i, 1 ≤ E i)
    (events : ∀ i, (t i (omega (F i).K)).wp (part1Laws.fn 1) 1 0 ≤ (p i * E i : ℕ)) :
    ∃ᵈ (s : Resumed) (C₀ : ℕ), ∃ books, ∀ i, ∀ C ≥ C₀, (Setting.printed devC).Executes s.prog (printedQubits C) books
        (F i) (rest i) ((F i).scaledCoords <$> (F i).inner.bind (t i)) ∧
      ∀ good, (t i (omega (F i).K)).Sure part1Ans good →
        Program.VegasGiven s.prog ((F i).x, rest i) (E i * IntLat.TT C (F i).n ·) (IntLat.TT C (F i).n)
          fun y => ∃ x, y = (F i).scaledCoords x ∧ good x := by
  obtain ⟨u, hu⟩ := exists_server
  have count i : (E i + 1 : ℝ) ≤ E i * 2 := by linarith [(Nat.one_le_cast (α := ℝ)).2 (pos i)]
  obtain ⟨s, C₀, _, books, H⟩ := Serves.exists_vegas (𝓢 := .printed devC) hu.answersOn (serves_runs hu)
    (t := fun i => ((F i).inner.bind (t i)).bind fun r => .pure ((F i).scaledCoords r)) (degree_of_tables F rest)
    (F ·|>.gives.degree_pos) (fun c => ((feas c).bind (.pure (by poly))).le prepared)
    (fun i => (plain_approxText.asks_bind (asks i)).bind fun _ _ => .pure) hp
    (fun i => (plain_approxText.wp ..).trans_le (events i)) count
  have time C n β : IntLat.TT 0 n 1 * β ^ C = IntLat.TT C n β := by simp [IntLat.TT]
  simp only [time] at H
  exact ⟨s, C₀, books, fun i C hC => (H i C hC).imp_right fun vegas good sure =>
    vegas _ ((plain_approxText.sure_bind sure).bind fun x ok => .pure fun _ => ⟨x, rfl, ok⟩)⟩

/-! ## Lemma 30.2 -/

/-- The calls in Lemma 30.2: of Propositions 7.5 and 7.3, within their hypotheses. -/
private def Occurs (n : ℕ) (x : Part1.Query) : Prop := Part1.Ok n x ∧ ∀ q, x ≠ Part1.shape q

private theorem mem_drawLaws {q : Draw} {μ : PMF (drawSig.Answer q)}
    (near : 1 ≤ q.m → IntLat.IsDraw q → ∀ S, |μ.prob S - IntLat.drawProb q S| ≤ q.ε) : μ ∈ drawLaws q :=
  fun valid => PMF.tv_le_of_pr _ _ fun S => by
    have close := near valid.pos valid.isDraw S
    rw [← IntLat.pr_law valid.posDef valid.sSq_pos] at close
    exact sub_le_iff_le_add'.1 (abs_le.1 close).2

/-- On these calls, an oracle that answers as Propositions 7.5 and 7.3 say has laws in `part1Laws`. -/
private theorem AnswersPartOne.mem {O : Part1.Oracle} (h : AnswersPartOne O) {n : ℕ} (past) :
    ∀ x, Occurs n x → O past x ∈ part1Laws x
  | .inl ⟨m, G⟩, ⟨⟨pos, _, form⟩, _⟩ =>
    have ⟨fails, short⟩ := h.dual past m G pos form
    ⟨fun _ occurs X e => short X (e ▸ occurs), fun _ _ => fails⟩
  | .inr (.inl q), _ => mem_drawLaws (h.draw past q)
  | .inr (.inr q), ⟨_, other⟩ => (other q rfl).elim

/-- The expected number of calls, for an oracle with laws in `L`. -/
private theorem mean_le_wp {S : Interface} {α : Type} {t : Alg S α} {L : Laws S} {O : S.Oracle}
    (h : ∀ past x, O past x ∈ L x) (N : ℕ) : ∑' x, t.run O N [] 0 x * x.history.length ≤ t.wp (L.fn 1) 0 0 :=
  calc _ ≤ ∑' x, t.run O N [] 0 x * x.cost 1 0 0 :=
        ENNReal.tsum_le_tsum fun x => mul_le_mul_right (by simp [Run.cost]) _
    _ ≤ t.wp (L.fn 1) 0 0 := by simpa using expectation_le_wp (L := L) (h := []) (r := 0) h 1 0 0

/-- The expected number of executions, for every such oracle. -/
private theorem AnswersPartOne.mean_le {O : Part1.Oracle} (h : AnswersPartOne O) {α : Type} {t : Alg Part1 α} {n : ℕ}
    (occurs : t.Asks part1Ans (Occurs n)) (N : ℕ) :
    ∑' x, t.run O N [] 0 x * x.history.length ≤ t.wp (part1Laws.fn 1) 0 0 :=
  (mean_le_wp (L := fun x => {μ | Occurs n x → μ ∈ part1Laws x}) h.mem N).trans <|
    wp_mono_fn (good_part1 1) le_rfl fun x asked _ => Laws.fn_mono (fun _ law => law (occurs x asked)) le_rfl

/-- PAPER. For the further steps in Lemma 30.2, not printed: a full-rank set of norm at most `12 m` is a short
answer. -/
theorem bitlen_dual_le {q : dualSig.Query} {X} (form : Matrix.PosDef q.2) (short : IsShortDual q.2 X ((12 * q.1) ^ 2)) :
    leafCount (some X) ≤ ((InterfaceCode.q (S := Part1) (.inl q)).size + 2) ^ 5 := by
  have query : leafCount q.2 ≤ (InterfaceCode.q (S := Part1) (.inl q)).size :=
    (Nat.le_add_left ..).trans (Nat.le_add_left ..)
  calc leafCount (some X) = 2 + leafCount X := rfl
    _ ≤ 2 + (4 * leafCount q.2 + 14) * leafCount q.2 := by grw [leafCount_short_le_sq form short]
    _ ≤ (leafCount q.2 + 2) ^ 5 := by ring_nf; omega
    _ ≤ _ := by gcongr

/-- An oracle as in `PositiveRuns` exists, with short answers. -/
theorem exists_answersPartOne : ∃ O, AnswersPartOne O ∧
    ∀ h x, ∀ y ∈ (O h x).support, leafCount y ≤ ((InterfaceCode.q x).size + 2) ^ 5 := by
  have dual (q : dualSig.Query) :
      ∃ o : dualSig.Answer q, leafCount o ≤ ((InterfaceCode.q (S := Part1) (.inl q)).size + 2) ^ 5 ∧
      (Matrix.PosDef q.2 → ∃ X ∈ o, IsShortDual q.2 X ((12 * q.1) ^ 2)) := by
    by_cases form : Matrix.PosDef q.2
    · obtain ⟨X, det_ne, short⟩ := QL.Part1.exists_isShortDual_card_sq form
      have short : IsShortDual q.2 X ((12 * q.1) ^ 2) := by
        refine ⟨det_ne, fun i => (short i).trans ?_⟩
        rw [Fintype.card_fin]
        gcongr
        linarith [q.1.cast_nonneg (α := ℚ)]
      exact ⟨some X, bitlen_dual_le form short, fun _ => ⟨X, rfl, short⟩⟩
    · exact ⟨none, (Nat.le_add_left 2 _).trans (Nat.le_self_pow (by omega) _),
        fun h => (form h).elim⟩
  have draw (q : Draw) : ∃ μ ∈ drawLaws q, ∀ y ∈ μ.support, drawAns 3 q y := by
    by_cases valid : q.Valid
    · obtain ⟨_, server⟩ := exists_server
      obtain ⟨μ, -, near, fits⟩ := server.law q valid
      exact ⟨μ, fun _ => near, fun y mem => IntLat.bitlen_fits_le q y (fits y mem)⟩
    · obtain ⟨y, short⟩ := IntLat.exists_drawAns (c := 3) (by omega) q
      exact ⟨.pure y, fun h => (valid h).elim, by simpa using short⟩
  choose o small short using dual
  choose μ law bits using draw
  refine ⟨.fresh fun | .inl q => .pure (o q) | .inr (.inl q) => μ q | .inr (.inr _) => .pure none,
    ⟨fun _ m G _ form => ?_, fun _ q pos ok S => ?_⟩, ?_⟩
  · obtain ⟨X, e, short⟩ := short ⟨m, G⟩ form
    simpa [Interface.Oracle.fresh, PMF.prob, Option.mem_def.1 e] using short
  · exact IntLat.pr_law ok.posDef ok.width_pos S ▸ (PMF.abs_pr_sub_le_tv ..).trans (law q (ok.valid pos))
  · rintro _ (q | q | q) y mem
    · exact (PMF.mem_support_pure_iff ..).1 mem ▸ small q
    · have query : leafCount q ≤ (InterfaceCode.q (Part1.draw q)).size :=
        (Nat.le_add_left ..).trans (Nat.le_add_left ..)
      exact (bits q y mem).trans
        ((Nat.pow_le_pow_left (Nat.add_le_add_right query 2) 3).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    · exact (PMF.mem_support_pure_iff ..).1 mem ▸ (Nat.le_add_left 2 _).trans (Nat.le_self_pow (by omega) _)

namespace PosQuery.Valid

variable {K : Type} [Field K] [NumberField K] [GaloisOverReal K] [Based K] [Enumeration (Conjugation K)]
  {q : PosQuery K} (valid : q.Valid)
include valid

private theorem occurs : (q.positive devC (omega K)).Asks part1Ans (Occurs (finrank ℚ K)) := fun x asked =>
  ⟨valid.asks one_le_devC x asked, by
    obtain ⟨_, rfl | ⟨_, rfl, -⟩⟩ := (valid.abides one_le_devC).asks x asked <;> nofun⟩

private theorem mean_le {O : Part1.Oracle} (h : AnswersPartOne O) (N : ℕ) :
    ∑' x, (q.positive devC (omega K)).run O N [] 0 x * x.history.length ≤ 4 * conjugationCount K :=
  (h.mean_le valid.occurs N).trans
    (by simpa using valid.wp_le one_le_devC (deviation K) (p := 1) (T := 1) (by simp) 0)

/-- There is a correct output, so that oracles as in `PropForm` exist and the statement is not vacuous. -/
theorem exists_correct : ∃ r, q.Correct devC r := by
  obtain ⟨O, answers, -⟩ := exists_answersPartOne
  obtain ⟨_, server⟩ := exists_server
  have sure := (valid.abides one_le_devC).sure
  have laws x (asked : (q.positive devC (omega K)).Asked part1Laws.ans x) : (part1Laws x).Nonempty :=
    ⟨_, answers.mem [] x (valid.occurs x (asked.mono (serves_runs server).refines.laws))⟩
  have finite := ne_top_of_le_ne_top (by finiteness)
    (valid.wp_le one_le_devC (deviation K) (p := 0) (T := 0) (fun _ _ => le_rfl) 1)
  by_contra! none
  refine absurd (one_le_of_halts (m := 0) laws finite fun c => ?_) (by simp)
  exact (wp_mono (g := 0) (good_part1 0) fun r out => (none r (sure r out)).elim).trans (by simp [wp_zero])

end PosQuery.Valid

private abbrev FieldInp.Admits (F : FieldInp) (q : PosQuery F.K) : Prop := q.Valid

/-- The input of the algorithm of Lemma 30.2. -/
private structure PosInp : Type extends FieldInp where
  r : Matrix (Fin k) (Fin 1) ℤ
  B : Matrix (Fin (k * toFieldInp.n)) (Fin toFieldInp.n) ℚ
  G : Matrix (Fin (k * toFieldInp.n)) (Fin toFieldInp.n) ℤ
  α : ℚ
  m : Conjugation K → Fin (toFieldInp.n + 1)
  ranks : ∀ a, r a 0 = m (c a)
  valid : toFieldInp.Admits (toFieldInp.posQuery m B G α)

private noncomputable abbrev PosInp.query (p : PosInp) : PosQuery p.K := p.posQuery p.m p.B p.G p.α

private theorem read_posInp : let Γ := Ctx.given fun p : PosInp => (p.x, p.r, p.B, p.G, p.α)
    Γ.After fun w => FieldInp.Known (Γ.on w) PosInp.toFieldInp ∧ Poly (Γ.on w) PosInp.query :=
  (known_of_tables PosInp.toFieldInp fun p => (p.r, p.B, p.G, p.α)).bind fun _ ⟨known, rest⟩ => by
    hold query := known.posQuery rest.fst PosInp.ranks rest.snd.fst rest.snd.snd.fst rest.snd.snd.snd
    exact .now ⟨known, query⟩

/-- Lemma 30.2 on the machine: the output and the executions. -/
theorem lem_positive : ∃ᵈ (s : Resumed) (C : ℕ), PositiveRuns s.prog C devC := by
  obtain ⟨_, prepared, -, known, query⟩ := read_posInp
  have events (p : PosInp) :
      (p.query.positive devC (omega p.K)).wp (part1Laws.fn 1) 1 0 ≤ (5 * (4 * p.k) : ℕ) := by
    refine (PosQuery.Valid.wp_le p.valid one_le_devC (deviation p.K) (T := 1) (fun _ _ => le_rfl) 1).trans ?_
    have pos := p.gives.count_pos
    rw [← eq_conjCount p.c]
    norm_cast
    omega
  obtain ⟨s, C, H⟩ := exists_writesScaled (t := fun p : PosInp => p.query.positive devC) prepared known
    (fun _ => feas_after_omega known.one known.enum fun le hω =>
      feas_positive (known.one.le le) hω (known.n.bd.le le) (query.le le) (poly_gram_basis (known.one.le le) hω)
        fun _ => PosInp.valid _)
    (·.valid.asks one_le_devC) (.const 5) (fun p => Nat.mul_pos four_pos p.gives.count_pos) events
  refine ⟨s, C, H.imp fun _ H F r B G α m ω ranks out => ?_⟩
  obtain rfl : ω = omega F.K := sure_approxText _ out
  intro q valid
  let p : PosInp := ⟨F, r, B, G, α, m, ranks, valid⟩
  obtain ⟨executes, vegas⟩ := H p C le_rfl
  refine ⟨executes, ?_, fun O answers N => eq_conjCount F.c ▸ PosQuery.Valid.mean_le valid answers N⟩
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using vegas _ (PosQuery.Valid.abides valid one_le_devC).sure

/-! ### The further steps -/

private instance : InterfaceCode.Inj Part1 :=
  have : InterfaceCode.Inj dualSig := ⟨fun ⟨m, G⟩ ⟨m', G'⟩ h => by
    obtain rfl : m = m' := congrArg UnaryNumber.n (Enc.Injective.inj (BinaryTree.cons.inj h).1)
    exact congrArg _ (Enc.Injective.inj (BinaryTree.cons.inj h).2)⟩
  have : InterfaceCode.Inj drawSig := ⟨Enc.Injective.inj (α := Draw)⟩
  have : InterfaceCode.Inj shapeSig := ⟨fun ⟨m, G, X, H, s, ε⟩ ⟨m', G', X', H', s', ε'⟩ h => by
    obtain rfl : m = m' := congrArg UnaryNumber.n (Enc.Injective.inj (BinaryTree.cons.inj h).1)
    obtain ⟨⟩ : (G, X, H, s, ε) = (G', X', H', s', ε') := Enc.Injective.inj (BinaryTree.cons.inj h).2
    rfl⟩
  inferInstanceAs (InterfaceCode.Inj (dualSig ⊞ (drawSig ⊞ shapeSig)))

/-- How the answers are read. -/
@[instance_reducible] private def decAnswer : ∀ q : Part1.Query, Dec (Part1.Answer q)
  | .inl q => inferInstanceAs (Dec (Option (Matrix (Fin q.1) (Fin q.1) ℤ)))
  | .inr (.inl q) => inferInstanceAs (Dec (Fin q.m → ℤ))
  | .inr (.inr q) => inferInstanceAs (Dec (Option (Matrix (Fin q.m) (Fin q.m) ℤ)))

attribute [local instance] decAnswer

/-- The rank in the query tells how the answer is read. -/
private theorem polyDec_answers {Γ : Ctx} : PolyDec (Γ.all fun _ => Part1.Query) fun p => Part1.Answer p.2.1 := by
  let Δ := (Γ.all fun _ => Part1.Query).ext (fun _ => BinaryTree) fun _ _ => True
  let rank (x : Part1.Query) : ℕ := match x with | .inl q => q.1 | .inr (.inl q) => q.m | .inr (.inr q) => q.m
  have asked : Poly Δ fun p => enc p.1.2.1 := (Poly.var.weaken : Poly Δ fun p => p.1.2.1).of_enc fun _ => rfl
  have answer : Poly Δ fun p => p.2.1 := .var
  have hm : PolyU Δ fun p => rank p.1.2.1 :=
    (Poly.ite' asked.val_hd.val_eq_nil asked.val_tl.val_hd asked.val_tl.val_tl.val_hd).of_enc
      (by rintro ⟨⟨_, _ | _ | _, _⟩, _⟩ <;> rfl)
  have vector : Poly Δ fun p => enc (dec p.2.1 : Fin (rank p.1.2.1) → ℤ) :=
    ((PolyDec.pi (.fin hm) .int).app answer).of_enc fun _ => rfl
  have matrix : Poly Δ fun p => enc (dec p.2.1 : Option (Matrix (Fin (rank p.1.2.1)) (Fin (rank p.1.2.1)) ℤ)) :=
    ((PolyDec.option (.matrix (.fin hm) (.fin hm) .int)).app answer).of_enc fun _ => rfl
  exact (Poly.ite' asked.val_hd.val_eq_nil matrix (.ite' asked.val_tl.val_hd.val_eq_nil vector matrix)).of_enc
    (by rintro ⟨⟨_, _ | _ | _, _⟩, _⟩ <;> rfl)

/-- The correct answers of at most `b` bits. -/
private def upTo (b : ℕ) : AllowedAnswers Part1 := fun x y => part1Ans x y ∧ bitSize y ≤ b

private def heard (b : ℕ) : AllowedAnswers (Common.askSig Part1.Query Part1.Answer) := fun x o => ∃ y ∈ o, upTo b x y

private theorem sure_spoken {b : ℕ} (x) : (spokenOne x).Sure (AllowedAnswers.add ⊤ (heard b)) (upTo b x) := by
  rintro _ ⟨_, ⟨y, rfl, short⟩, rfl⟩
  exact short

/-- The calls as messages take polynomial time. -/
private theorem feas_spoken {Γ : Ctx} {b : Γ.ι → ℕ} {P : Γ.ι → Part1.Query → Prop} (hb : PBd Γ b) :
    Feas (Γ.query (fun _ => Part1) P) (fun p => AllowedAnswers.add ⊤ (heard (b p.1))) fun p => spokenOne p.2.1 := by
  have call : Poly (Γ.ext (fun _ => Part1.Query) P) fun p => p.2.1 := .var
  refine .bind (.ask ((PolyT.const _).cons call) (.of_le ((PBd.const 2).add hb.weaken) ?_))
    (.pure (PolyT.congr (PolyT.tl Poly.var) ?_))
  · rintro p _ ⟨y, rfl, -, short⟩
    exact Nat.add_le_add_left ((leafCount_le_length_bitsOf y).trans short) 2
  · rintro ⟨p, _, y, rfl, -⟩
    rfl

section
variable {α : Type} {t : Alg Part1 α} {n : ℕ}

private theorem asked_spoken {b x} (asked : (t.subst spokenOne).Asked (AllowedAnswers.add ⊤ (heard b)) (.inr x)) :
    t.Asked part1Ans x :=
  Asks.subst_asked (ok' := Sum.elim ⊤ (t.Asked part1Ans)) (fun q _ => sure_spoken q)
    (fun _ asked => .bind (.ask (asked.mono fun _ _ => And.left)) fun _ _ => .pure) _ asked

private theorem allowed (calls : t.Asks part1Ans (Occurs n)) : Common.AllowedAsk heard (t.subst spokenOne) partOne := by
  rintro b x asked _ ⟨O, past, answers, rfl⟩ o possible short
  obtain ⟨y, drawn, rfl⟩ := (PMF.mem_support_map_iff ..).1 possible
  obtain ⟨_, server⟩ := exists_server
  exact ⟨y, rfl, (serves_runs server).refines.laws x y ⟨_, answers.mem past x (calls x (asked_spoken asked)), drawn⟩,
    short y rfl⟩

private theorem events_spoken (calls : t.Asks part1Ans (Occurs n)) :
    (t.subst spokenOne).events (Laws.fair.add (S' := Common.askSig _ _) partOne) ≤ t.events part1Laws := by
  refine (wp_subst ..).trans_le (wp_mono_fn (good_part1 _) le_rfl fun x asked f => add_le_add_right (iSup₂_le ?_) _)
  rintro _ ⟨O, past, answers, rfl⟩
  exact (PMF.tsum_map_mul ..).trans_le (le_iSup₂_of_le _ (answers.mem past x (calls x asked)) le_rfl)

end

/-- There is an oracle with short answers. -/
private theorem exists_speaker : ∃ K : AnswerLaw (64 * 1), Common.Letter.AnswersByLetters K partOne ∧
    ∀ t, K.law.chance t ≠ 0 → Common.Letter.AnswersFit partOne (fun y => (bitSize y + 2) ^ 6) t.base.log := by
  obtain ⟨O, answers, short⟩ := exists_answersPartOne
  let L : Common.OracleClass Part1.Query Part1.Answer := fun x => {(O [] x).map some}
  have total : L.Total := ⟨fun _ => Set.singleton_nonempty _⟩
  have le x : L x ⊆ partOne x := Set.singleton_subset_iff.2 ⟨O, [], answers, rfl⟩
  have : Enc.Injective Part1.Query := ⟨InterfaceCode.Inj.inj⟩
  obtain ⟨K, speaks, kept⟩ := Common.Letter.exists_speaks L
  refine ⟨K, speaks.mono le, fun t possible => (kept _ ?_ t possible).mono le⟩
  rintro x _ rfl y possible
  obtain ⟨_, drawn, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 possible
  have written : leafCount x ≤ bitSize x := leafCount_le_length_bitsOf x
  calc _ ≤ 2 * leafCount y := length_bitsOf_le y
    _ ≤ (bitSize x + 2) * (bitSize x + 2) ^ 5 :=
        Nat.mul_le_mul (by omega) ((short [] x y drawn).trans (Nat.pow_le_pow_left (Nat.add_le_add_right written 2) 5))
    _ = _ := (pow_succ' ..).symm

/-- The steps for answers of at most `(2 Z + 2)^c` bits. -/
private theorem steps_le {l E Z e d c : ℕ} (hE : E + 1 ≤ (l + 2) ^ e) (hZ : 2 * Z + 2 ≤ (l + 2) ^ e) :
    (E + 1) * (l + 0 + (2 * Z + 2) ^ c + 2) ^ d ≤ (l + 2) ^ ((e + 2) * (d + 1) * (c + 1)) := by
  have power {i j} (le : i ≤ j) : (l + 2) ^ i ≤ (l + 2) ^ j := Nat.pow_le_pow_right (by omega) le
  have answers : (2 * Z + 2) ^ c ≤ (l + 2) ^ (e * c + 1) :=
    ((Nat.pow_le_pow_left hZ c).trans_eq (pow_mul ..).symm).trans (power (Nat.le_succ _))
  have input : l + 2 ≤ (l + 2) ^ (e * c + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have sum : l + 0 + (2 * Z + 2) ^ c + 2 ≤ (l + 2) ^ (e * c + 2) := by
    rw [pow_succ _ (e * c + 1)]
    nlinarith
  calc _ ≤ (l + 2) ^ e * ((l + 2) ^ (e * c + 2)) ^ d := Nat.mul_le_mul hE (Nat.pow_le_pow_left sum d)
    _ = (l + 2) ^ (e + (e * c + 2) * d) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := power (by nlinarith [Nat.zero_le (e * d), Nat.zero_le (e * c), Nat.zero_le (d * c), Nat.zero_le c])

/-- The steps between the calls are polynomial in the input and in the length `b` of the answers. -/
private theorem feas_further {Γ : Ctx} {p : Γ.ι → PosInp} {b : Γ.ι → ℕ}
    (known : FieldInp.Known Γ fun i => (p i).toFieldInp) (query : Poly Γ fun i => (p i).query) (hb : PBd Γ b) :
    Feas Γ (fun i => upTo (b i)) fun i => (p i).scaledCoords <$> (p i).inner.bind ((p i).query.positive devC) := by
  have conj := known.enum
  have run : Feas Γ (fun i => upTo (b i)) fun i => (p i).inner.bind ((p i).query.positive devC) :=
    .bind_share (feas_approxText known.one conj (by poly)) (fun _ => sure_approxText) fun hω =>
      feas_positive known.one.weaken hω known.n.bd.weaken query.weaken (poly_gram_basis known.one.weaken hω)
        (fun j => (p j.1).valid) (fun _ _ _ h => h.1)
        ⟨0, _, hb.weaken, fun _ _ _ h => le_add_left ((leafCount_le_length_bitsOf _).trans h.2)⟩
  exact run.bind (.pure (by poly))

private noncomputable abbrev PosInp.input (p : PosInp) := (p.x, p.r, p.B, p.G, p.α)

private noncomputable abbrev PosInp.text (p : PosInp) : Alg Part1 ((Fin p.k → Fin p.n → ℚ) × ℚ) :=
  p.scaledCoords <$> p.inner.bind (p.query.positive devC)

private theorem feas_messages : Feas (Common.untoldCtx (fun p : PosInp × ℕ => 0 + p.2) fun p => p.1.input)
    (fun p => AllowedAnswers.add ⊤ (heard p.2)) fun p => p.1.text.subst spokenOne := by
  obtain ⟨w, prepared, -, known, query⟩ := read_posInp
  let Δ := Common.untoldCtx (fun p : PosInp × ℕ => 0 + p.2) fun p => p.1.input
  have given : Δ.Le (.given PosInp.input) (·.1) := .of_sz .inp (PBd.sz.of_le fun _ => Nat.le_add_left ..)
  have longest : PBd Δ (·.2) := Common.pbd_untold.of_le fun _ => Nat.le_add_left ..
  have held : (Δ.on fun p => w p.1).Le ((Ctx.given PosInp.input).on w) (·.1) := ⟨.inp, given.bounds⟩
  have text : Feas Δ (fun p => upTo p.2) fun p => p.1.text :=
    (feas_further (known.le held) (query.le held) longest).le (.on (prepared.inp.le given))
  exact text.subst (feas_spoken longest) (fun _ q _ => sure_spoken q) fun _ _ => trivial

private theorem PosInp.asks (p : PosInp) {ok} (asks : (p.query.positive devC (omega p.K)).Asks part1Ans ok) :
    p.text.Asks part1Ans ok := (plain_approxText.asks_bind asks).bind fun _ _ => .pure

private theorem PosInp.events_le (p : PosInp) : p.text.events part1Laws ≤ (5 + 9 * conjugationCount p.K : ℕ) := by
  refine (plain_approxText.wp ..).trans_le ?_
  exact (p.valid.wp_le one_le_devC (deviation _) (p := 1) (T := 1) (fun _ _ => le_rfl) 1).trans_eq (by push_cast; ring)

/-- The number of events and the lengths of the calls are polynomial in the input. -/
private theorem exists_lengths {Γ : Ctx} {p : Γ.ι → PosInp} (known : FieldInp.Known Γ fun i => (p i).toFieldInp)
    (query : Poly Γ fun i => (p i).query) : ∃ᵈ e : ℕ, ∀ i, 5 + 9 * conjugationCount (p i).K + 1 ≤ (Γ.sz i + 2) ^ e ∧
      ∃ Z, 2 * Z + 2 ≤ (Γ.sz i + 2) ^ e ∧ (p i).text.Asks part1Ans (leafCount · ≤ Z) := by
  obtain ⟨Z, hZ, short⟩ := exists_short_calls (C₂ := devC) known.one known.inner known.n.bd query fun i => (p i).valid
  have count := known.k.bd
  have sizes : PBd Γ fun i => 5 + 9 * (p i).k + 1 + (2 * Z i + 2) := by poly
  exact sizes.exists_le.imp fun e bound i => ⟨eq_conjCount (p i).c ▸ le_of_add_le_left (bound i), Z i,
    le_of_add_le_right (bound i), (p i).asks (short i)⟩

/-- The further steps of Lemma 30.2 on the machine. -/
theorem positive_steps : ∃ᵈ (s : Tape.Source) (d : ℕ), PositiveSteps devC s.oracle d := by
  obtain ⟨s, closes⟩ := Common.exists_gambler (u := fun _ _ => 0) (x := PosInp.input)
    (t := fun p => p.text.subst spokenOne) (ans := fun _ => heard) feas_messages polyDec_answers
  obtain ⟨_, -, -, known, query⟩ := read_posInp
  obtain ⟨e, lengths⟩ := exists_lengths known query
  refine ⟨s.1, (e + 2) * (s.2 + 1), s.1.classical_oracleWith _, exists_speaker,
    fun F r B G α m ω ranks out valid => ?_⟩
  obtain rfl : ω = omega F.K := sure_approxText _ out
  let p : PosInp := ⟨F, r, B, G, α, m, ranks, valid⟩
  have calls := p.asks (PosQuery.Valid.occurs p.valid)
  obtain ⟨executes, -, gambles⟩ := closes p partOne (allowed calls)
  obtain ⟨events, Z, room, short⟩ := lengths p
  refine ⟨executes, fun c K speaks kept => ?_⟩
  have answers y (asked : (p.text.subst spokenOne).Asked (AllowedAnswers.add ⊤ (heard ((2 * Z + 2) ^ c))) (.inr y)) :
      (bitSize y + 2) ^ c ≤ (2 * Z + 2) ^ c := Nat.pow_le_pow_left (Nat.add_le_add_right ((length_bitsOf_le y).trans
        (Nat.mul_le_mul_left 2 (short y (asked_spoken asked)))) 2) c
  have run := (gambles _ _ answers).vegas _ (ENNReal.natCast_ne_top _) ((events_spoken calls).trans p.events_le) K
    speaks kept
  refine ⟨run.terminates, fun T => (run.steps T).trans ?_⟩
  have written := Nat.pow_le_pow_left (Nat.add_le_add_right (leafCount_le_length_bitsOf p.input) 2) e
  exact_mod_cast steps_le (events.trans written) (room.trans written)

/-! ## Proposition 30.4 -/

/-- The input of Algorithm 30.3. -/
private structure FormInp : Type extends FieldInp where
  B : Matrix (Fin (k * toFieldInp.n)) (Fin toFieldInp.n) ℚ
  𝔳 : Conjugation K → FractionalIdealOf K
  j : ℕ
  basis : ∀ c, IsIdealBasis (𝔳 c) fun i => toFieldInp.rows B (toFieldInp.row c i)
  lt : j < jOne toFieldInp.n

private theorem read_formInp : let Γ := Ctx.given fun p : FormInp => (p.x, p.B, p.j)
    Γ.After fun w => FieldInp.Known (Γ.on w) FormInp.toFieldInp ∧ Poly (Γ.on w) FormInp.𝔳 ∧ Poly (Γ.on w) FormInp.j :=
  (known_of_tables FormInp.toFieldInp fun p => (p.B, p.j)).bind fun _ ⟨known, rest⟩ => by
    hold ideals : Poly _ FormInp.𝔳 := (known.ideals (known.rows (known.k.un_mul known.n).bd rest.fst)).congr fun p =>
      funext fun _ => spanIdeal_eq (p.basis _)
    exact .now ⟨known, ideals, rest.snd⟩

/-- The executions of the algorithm of Lemma 30.2, whatever it returns outside its hypotheses. -/
private theorem callsAtMost_formAlg {K : Type} [Field K] [NumberField K] [GaloisOverReal K] [Based K]
    [Enumeration (Conjugation K)] {𝔳 : Conjugation K → FractionalIdealOf K} (ne : ∀ c, 𝔳 c ≠ 0) {j B : ℕ}
    (short : (formAlg (omega K) j 𝔳).Asks (posAns devC) fun q => leafCount q ≤ B) :
    (formAlg (omega K) j 𝔳).CallsAtMost (fun q x => q.Valid → q.Correct devC x) ((j + 1) * conjugationCount K ^ j)
      fun q => q.Valid ∧ leafCount q ≤ B := by
  have valid := formAlg_asks one_le_devC ne j
  refine callsAtMost ((formAlg_wp_le j 𝔳 ne le_rfl _ 1 0).trans_eq (by simp)) fun q asked => ?_
  have correct := (mono_of_asked fun q asked _ answer => answer (valid q asked)).2 q asked
  exact ⟨valid q correct, short q correct⟩

/-- Proposition 30.4 on the machine. -/
theorem prop_form : ∃ᵈ (s : Resumed) (C : ℕ), PropForm s.prog C devC := by
  obtain ⟨_, prepared, -, known, ideals, level⟩ := read_formInp
  have ne (p : FormInp) (c) : p.𝔳 c ≠ 0 := (p.basis c).ne
  have events (p : FormInp) : (formBy devC (omega p.K) p.j p.𝔳).wp (part1Laws.fn 1) 1 0 ≤
      (4 * p.k * (leafRounds p.j p.𝔳 + 6) * ((p.j + 1) * p.k ^ p.j) : ℕ) := by
    refine (formBy_wp_le one_le_devC (deviation p.K) (T := 1) (fun _ _ => le_rfl) 1 (ne p) p.j).trans_eq ?_
    rw [← eq_conjCount p.c]
    push_cast
    ring
  have rounds := pbd_leafRounds known.one known.n.bd (by poly [ideals, known.n.bd]) FormInp.lt ne fun p =>
    framed_of_leafCount (ne p) (leafCount_apply_le _)
  obtain ⟨s, C, H⟩ := exists_writesScaled (t := fun (p : FormInp) ω => formBy devC ω p.j p.𝔳) prepared known
    (fun _ => feas_after_omega known.one known.enum fun le hω =>
      feas_formBy one_le_devC (known.one.le le) (known.enum.le le) hω (known.n.bd.le le) (level.le le)
        (fun _ => FormInp.lt _) (ideals.le le) (fun _ => ne _) (by poly [ideals.le le, known.n.bd.le le]) fun _ =>
          framed_of_leafCount (ne _) (leafCount_apply_le _))
    (fun p => (formBy_abides one_le_devC (ne p)).asks) (((PBd.const 4).mul known.k.bd).mul (rounds.add (.const 6)))
    (fun p => Nat.mul_pos p.j.succ_pos (Nat.pow_pos p.gives.count_pos)) events
  obtain ⟨_, bound, short⟩ := formAlg_asks_short one_le_devC ideals known.one known.inner ne level FormInp.lt
  obtain ⟨d, bits⟩ := bound.exists_le
  refine ⟨s, C + d, H.imp fun _ H F B 𝔳 j ω basis lt out => ?_⟩
  obtain rfl : ω = omega F.K := sure_approxText _ out
  let p : FormInp := ⟨F, B, 𝔳, j, basis, lt⟩
  obtain ⟨executes, vegas⟩ := H p (C + d) (Nat.le_add_right ..)
  have power := Nat.pow_le_pow_right (n := leafCount (F.x, B, j) + 2) (by omega) (Nat.le_add_left d C)
  have calls := callsAtMost_formAlg (ne p) ((short p).mono fun q le => le.trans ((bits p).trans power))
  rw [← eq_conjCount F.c] at calls
  refine ⟨executes, ?_, calls⟩
  simpa only [Nat.cast_mul, Nat.cast_succ, Nat.cast_pow] using vegas _ (formBy_abides one_le_devC (ne p)).sure

/-! ## The numbers of executions in the proof of Theorem 26.3 -/

/-- Proof of Theorem 26.3: at most `4 j₁ k^j₁ ≤ 16 n³ k^(lg n)` executions in (a), and `2` and `6 m ⌈lg 2m⌉` further
ones in (b). -/
theorem ideal_executions : IdealExecutions devC where
  forms F 𝔪 ω ne out O answers N := by
    obtain rfl : ω = omega F.K := sure_approxText _ out
    have ideals := twists_ne_zero ne
    have occurs : (scaled devC (omega F.K) 𝔪).Asks part1Ans (Occurs F.n) :=
      (Abides.subst ⟨formAlg_sure one_le_devC ideals _, formAlg_asks one_le_devC ideals _⟩ fun _ valid =>
        .tick_bind ⟨(valid.abides one_le_devC).sure, valid.occurs⟩).asks
    exact (answers.mean_le occurs N).trans (eq_conjCount F.c ▸ scaled_executions one_le_devC ne (deviation F.K))
  count F := eq_conjCount F.c ▸ count_le_rpow
  dual m pos G form O answers N :=
    (answers.mean_le (n := m) (.retry (.ask ⟨⟨pos, le_rfl, form⟩, nofun⟩)) N).trans
      ((wp_prepare pos form (T := 1) le_rfl 0).trans_eq (by simp))
  draws q pos shape half O near N :=
    (mean_le_wp (fun past d => mem_drawLaws (near past d)) N).trans (wp_retry_texts (shape.valid pos) half)

end NumberFields

end QL
