/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Main.Returns
public import QL.P01.MLWE.Poly
public import QL.P01.Dense.Gauss
public import QL.P01.Claims.Programs.Basic
import QL.Quantum.Texts.Calls.Serves
import QL.Lattice.Filtration.NdMax
public import QL.P01.Zero.Told

/-! # The quantum programs of Part 2 execute the printed algorithms -/

public section

namespace QL

open Alg ModuleLattices
open Sampler (Supplier)

section
variable {S : Interface} {h : ∀ q, Alg runSig (S.Answer q)} {ans : AllowedAnswers S} {valid : S.Query → Prop}
  {ok : Book → Seen S → Prop} {pages : Set ℕ}

private theorem shown_calls {α : Type} {u : Alg S α} (asks : u.Asks ans valid)
    (sure : ∀ q, valid q → (h q).Sure runLaws.ans (ans q)) {B levels} (hB : Long.Sees B levels) {l y}
    (run : (u.subst h).Shown (Long.display B) l (some y)) :
    u.Shown (Display.plain.withCalls fun q l o => (h q).Shown (Long.display B) l o ∧ valid q) l (some y) := by
  refine (Shown.of_subst (D := Long.display B) (D' := Display.plain.withCalls fun q l o =>
    ((h q).Shown (Long.display B) l o ∧ valid q) ∧ ∀ a ∈ o, ans q a) (ans' := ans) rfl
    (fun _ _ a seen => seen.2 a rfl) (fun q asked l o seen => ⟨⟨seen, asks q asked⟩, ?_⟩) run).of_calls
    fun _ _ _ => And.left
  rintro a rfl
  exact sure q (asks q asked) a (seen.out hB.answers_display)

variable (seen : SeenAs h valid ok pages) (sure : ∀ q, valid q → (h q).Sure runLaws.ans (ans q))
include seen

/-- The book for a level of the machine. -/
private theorem SeenAs.exists_book (Λ : ℕ) : ∃ book, ok book fun q l o =>
    (h q).Shown (Long.display (Stream.following fun τ => (Long.planOf · τ) '' {Λ})) l o ∧ valid q :=
  have ⟨τ, lists⟩ := seen
  ⟨⟨fun n s => (Long.planOf · (τ n s)) '' {Λ}, fun _ _ => Set.subsingleton_singleton.image _⟩,
    lists _ _ fun _ _ _ => subset_rfl⟩

include sure

/-- The calls of `u` are executions of the quantum algorithms `h`; for each key the machine runs at one level. -/
theorem SeenAs.performs (tier : ℕ → BinaryTree → ℕ) :
    ∃ books : Books, ∀ {α β : Type} [Enc α] [Enc β] {s κ T key} {x : α}
    {u : Alg S (Option β)}, Long.Runs s κ (enc x) (u.subst h) T {tier κ key} → u.Asks ans valid →
      Performs s.prog κ x u (ok (books [κ] key)) := by
  choose book shows using fun κ key => seen.exists_book (tier κ key)
  refine ⟨fun ps => book (ps.headD 0), fun run asks => ⟨_, shows _ _, fun input given => ?_⟩⟩
  obtain ⟨O, pos, short, enacted⟩ := run.enacted input given.1 given.begins
  refine ⟨64 * O, by omega, (enacted _ (Long.sees_planned _) _ le_rfl).mono fun l w r shown written => ?_⟩
  have fits := short w (shown.out (Long.sees_planned _).answers_display)
  obtain ⟨o, whole, rfl⟩ := shown_map.1 shown
  refine ⟨o, Behavior.to_loose (shown_calls asks sure (Long.sees_planned _) whole), written ▸ ?_⟩
  cases o
  exacts [Machine.word_nil _, prefix_bitList_word (fits.trans (by omega))]

theorem SeenAs.performsAll {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {n k key s C} {x : ∀ i, α i}
    {u : ∀ i, Alg S (Option (β i))} (runs : Long.RunsAll n k x (fun i => (u i).subst h) key s C)
    (asks : ∀ i, (u i).Asks ans valid) :
    ∃ books : Books, ∀ i κ, Performs s.prog κ (x i) (u i) (ok (books [κ] (key i))) :=
  have ⟨tier, runs⟩ := runs
  (seen.performs sure tier).imp fun _ performs i κ => performs (runs i κ).choose_spec.1 (asks i)
theorem SeenAs.performsTold {s ps N L₀} {u : List Bool → Alg S (List Bool)}
    (run : Machine.Conducts s ps N fun x => (u x).subst h) (room : L₀ ≤ s.words ps)
    (asks : ∀ x, (u x).Asks ans valid) : PerformsTold s.long ps L₀ u ok :=
  have ⟨Λ, leads⟩ := run
  have ⟨_, shows⟩ := seen.exists_book Λ
  ⟨_, _, shows, _, room, fun m hm input => ((leads input).enacted _ (Long.sees_planned _) m hm).mono
    fun _ y _ shown written => ⟨y, Behavior.to_loose (shown_calls (asks _) sure (Long.sees_planned _) shown), written⟩⟩

end

variable {stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))}

/-- The answers of the algorithm of Corollary 9.9. -/
@[expose] def certAns : AllowedAnswers certSig := fun y o => ∀ r ∈ o, filtAns y r.1

theorem sure_certAns (hs : Certifies stop) (y) (h : Proper y) : (stop y).Sure runLaws.ans (certAns y) :=
  (hs.sure y h.1 h.2).mono fun _ e r hr => (e r hr).1

section
variable {α : Type} {t : Alg filtSig α} {q₀ : ℕ}

theorem queried_eq : queried stop q₀ t = (queried (fun y => .ask (S := certSig) y) q₀ t).subst stop := by
  refine .trans (congrArg (t.hosted · []) (funext₂ fun y l => ?_)) (hosted_subst ..).symm
  refine congrArg (Alg.bind _) (funext fun _ => congrArg (Alg.bind · _) ?_)
  refine congrArg (Alg.bind · _) (congrArg (Alg.loop · _) (funext ?_))
  rintro ⟨_ | _, _⟩ <;> rfl

theorem asks_queried (h : Asking t q₀) :
    (queried (fun y => .ask (S := certSig) y) q₀ t).Asks certAns Proper := by
  have serves N : Alg.Serves filtAns t certAns (queryHost (fun y => .ask (S := certSig) y) N) ⊤ := by
    refine fun y l _ _ => sure_queryHost ?_
    rintro r o _ ⟨⟩
    exact ⟨o r rfl, trivial⟩
  exact asks_hosted (serves _) trivial fun y _ o _ =>
    .step_bind (.bind (.tries (.ask (h.valid y o))) fun _ _ => .step_bind .pure)

theorem reported_eq : reported stop q₀ t =
    (reported (π := fun _ => List Bool) (fun y => .ask (S := certSig) y) q₀ t).subst stop := by
  rw [reported, queried_eq]
  rfl

end

/-- The widths in Theorem B (d) are positive. -/
theorem ModuleLattices.ModuleLattice.pos_of_wide (Λ : ModuleLattice) {ε : ℚ} {s : ℝ}
    (wide : minWidth ε Λ.r * determinantSmoothing (spannedLattice Λ.b) ≤ s) : 0 < s := by
  have width_pos : 0 < minWidth ε Λ.r := by
    have rank_pos : 0 < Λ.r := Λ.rank ▸ Nat.mul_pos Λ.one_le Λ.one_le_n
    unfold minWidth
    positivity
  exact (mul_pos width_pos (Λ.isLat.etaDet_pos Λ.lattice_ne_bot)).trans_le wide

theorem isDgsInput_iff {y} : IsDgsInput y ↔ y.Valid := by
  constructor
  · rintro ⟨Λ, c, ε, sq, s, rfl, ε_pos, ε_le, sq_eq, wide⟩
    obtain ⟨ζ, realizes, isModLat⟩ := Λ.exists_realizes
    exact (DgsQuery.valid_of realizes isModLat Λ.one_le ε_pos ε_le (Λ.pos_of_wide wide) sq_eq wide).1
  · intro h
    let Λ := ModuleLattice.ofValid h.valid h.pos
    obtain ⟨ζ, realizes, -⟩ := Λ.exists_realizes
    exact ⟨Λ, y.c, y.ε, y.sq, √y.sq, rfl, h.eps_pos, h.eps_le, Real.sq_sqrt (mod_cast h.sq_pos.le),
      realizes.ndMax_lat ▸ h.wide⟩

variable [Supplier] {T₀ : Stopping}

/-- Theorem A (b), Corollaries 24.8 and 9.9; the program holds qubits only while it runs a circuit or a given
program. -/
theorem Budgeted.exists_filters (h : Budgeted stop T₀) : ∃ᵈ x : CheckedProg,
    @Filters _ (settings T₀) x.prog x.verifier x.C ∧ @HoldsInRuns _ (settings T₀) x.prog := by
  obtain ⟨x, verifier, filtration, carries⟩ := exists_filtrates h.certifies
  have filtering : @Filtering _ (settings T₀) x.prog :=
    (h.finding.performsAll (ans := ⊤) (fun _ _ _ _ => trivial) carries
      fun Λ => .bind (.ask ⟨Λ.valid, Λ.one_le_k⟩) fun _ _ => .pure).imp fun _ performs Λ κ _ => performs Λ κ
  exact ⟨x, ⟨verifier, filtration, filtering⟩, @Filtering.holdsInRuns _ (settings T₀) _ filtering h.returns
    fun Λ κ input _ given => (carries.choose_spec Λ κ).choose_spec.1.frugal input given.1 given.begins⟩

theorem Budgeted.filters (h : Budgeted stop T₀) : ∃ P V C, @Filters _ (settings T₀) P V C :=
  have ⟨_, filters, _⟩ := h.exists_filters
  ⟨_, _, _, filters⟩

theorem Budgeted.trying (h : Budgeted stop T₀) :
    SeenAs (S := trySig) (chainOnly stop) Proper (@Trying _ (settings T₀)) {0}ᶜ := by
  refine h.finding.imp fun _ finding plans book lists =>
    ⟨_, finding plans book lists, fun x l o seen => ?_⟩
  obtain ⟨_, _, _, ticked, rest, rfl⟩ := shown_bind.1 seen.1
  obtain ⟨r, run, rfl⟩ := shown_map.1 rest
  obtain rfl := shown_tick ticked
  exact ⟨r, ⟨run, seen.2⟩, rfl⟩

variable (paper : Budgeted stop T₀)
include paper

/-- Corollary 9.9 holds for the settings of `stop`. -/
@[expose, reducible] noncomputable def Budgeted.choices : Choices := @Choices.mk _ (settings T₀) paper.filters

/-- An algorithm `u` that puts no queries but those of the algorithm of Corollary 9.11 for `t`. -/
theorem Budgeted.performs (tier : ℕ → BinaryTree → ℕ) :
    ∃ books : Books, ∀ {α β γ : Type} [Enc β] [Enc γ] {t : Alg filtSig α}
    {q₀ s κ T key} (_ : Asking t q₀) {x : γ} {u : Alg certSig (Option β)},
      Long.Runs s κ (enc x) (u.subst stop) T {tier κ key} → (∀ ans ok,
        (reported (π := fun _ => List Bool) (fun y => .ask (S := certSig) y) q₀ t).Asks ans ok → u.Asks ans ok) →
      Performs s.prog κ x u (@Finding _ (settings T₀) (books [κ] key)) :=
  have ⟨books, performs⟩ := paper.finding.performs (sure_certAns paper.certifies) tier
  ⟨books, fun h _ _ run asks => performs run (asks _ _ ((asks_queried h).bind fun _ _ => .pure))⟩

section
variable {ι : Type} {In Out β : ι → Type} [∀ i, Enc (In i)] [∀ i, Enc (β i)] {p : FiltProblem In Out}
  {label : ι → BinaryTree} (blind : Indifferent (Function.onFun Eq label) p.key)
include blind

theorem FiltProblem.SolvedBy.queries [∀ i, Enc (Out i)] {x : ReportingProg} (h : p.SolvedBy stop x) :
    ∃ books : Books, ∀ i κ, @Queries _ (settings T₀) _ _ _ _ x.prog x.verifier κ (p.data i) (p.queries i)
      (p.text i) (books [κ] (label i)) := by
  obtain ⟨tier, executes⟩ := h.carries
  obtain ⟨key, keyed⟩ := have : Nonempty BinaryTree := ⟨.nil⟩; blind.exists_comp
  refine (paper.performs fun κ v => tier κ (key v)).imp fun _ performs i κ => ?_
  obtain ⟨T, run, -⟩ := executes i κ
  beta_reduce at run
  rw [FiltProblem.reported, reported_eq, keyed] at run
  exact ⟨performs (h.asking i) run fun _ _ => id, h.verifies.checks i⟩

theorem FiltProblem.ReadBy.queriesRead {f : ∀ i, Out i → Option (β i)} {P : Long.Source} (h : p.ReadBy stop f P) :
    ∃ books : Books, ∀ i κ, @QueriesRead _ (settings T₀) _ _ _ _ _ P.prog κ (p.data i) (p.queries i) (p.text i) (f i)
      (books [κ] (label i)) := by
  obtain ⟨tier, executes⟩ := h.executes
  obtain ⟨key, keyed⟩ := have : Nonempty BinaryTree := ⟨.nil⟩; blind.exists_comp
  refine (paper.performs fun κ v => tier κ (key v)).imp fun _ performs i κ => ?_
  obtain ⟨T, run⟩ := executes i κ
  rw [FiltProblem.read, FiltProblem.reported, reported_eq, keyed] at run
  exact performs (h.asking i) run fun _ _ asks => asks.bind fun _ _ => .pure

end

theorem Consults.queries {s ps N q₀ L₀ t} (h : Consults stop s ps N q₀ t) (room : L₀ ≤ s.words ps) :
    @QueriesTold _ (settings T₀) s.long ps L₀ q₀ t := by
  have run := h.conducts
  simp only [answered, queried_eq (stop := stop)] at run
  exact paper.finding.performsTold (sure_certAns paper.certifies) run room
    fun x => (asks_queried (h.asking x)).bind fun _ _ => .pure

theorem RunsTold.familyText {Q x t} (h : RunsTold stop Q x t) : @FamilyText _ (settings T₀) x.prog Q t :=
  fun a κ hκ => (h.consults a κ hκ).queries paper (h.room ..)

namespace ModuleLattices

theorem _root_.QL.DgsJobs.drawing {J} (h : DgsJobs (chainOnly stop) J) :
    ∃ δ, SeenAs (S := dgsSig) (dgsDraw J) DgsQuery.Valid (@Drawing _ (settings T₀) δ) {0} := by
  have hs := paper.certifies.stops
  obtain ⟨A, D, e, C, tier, τ, printed, simulates, right⟩ := h.right
  obtain ⟨books, performs⟩ := paper.trying.performs (fun y ok => hs.sure y ok.1 ok.2) tier
  refine ⟨⟨quickLam0, A.prog, D, printed, simulates, e, fun n k => budgetTime C n (k + 1),
    ⟨_, fun _ _ _ hn hκ => budgetTime_le_steps hn hκ le_rfl⟩, books⟩, fun _ => τ, fun plans book lists x => ?_⟩
  dsimp only [settings]
  by_cases valid : x.Valid
  swap
  · exact ⟨fun _ => none, 0, fun _ => 0, fun _ _ seen => (valid seen.2).elim⟩
  obtain ⟨_, implements, runs⟩ := right x valid
  obtain rfl := (implements ⟨(x.q, x.c, x.sq), valid, le_rfl⟩).circuit
  obtain ⟨R, circuit, runs⟩ := runs _ (isDgsInput_iff.2 valid) fun _ => isDgsInput_iff.1
  obtain ⟨n, read, shown⟩ := (OneRun.run (τ := τ) runs).seen
  refine ⟨_, n, read, fun l o seen =>
    ⟨fun d => ?_, DgsQuery.reads_output, R, circuit, shown (lists 0 rfl) l _ seen.1⟩⟩
  have decoder := implements ⟨d.1, isDgsInput_iff.1 d.2.1, d.2.2⟩
  refine ⟨decoder.output_fits, fun t => ⟨decoder.input_fits t, decoder.haltsOn t, ?_⟩⟩
  exact performs (decoder.executes t) ((isDgsInput_iff.1 d.2.1).scaled_ok t)

section
variable {dgs : ∀ x : DgsQuery, Alg runSig (dgsSig.Answer x)} {n k : ℕ} {δ}
  (drawing : SeenAs (S := dgsSig) dgs DgsQuery.Valid (@Drawing _ (settings T₀) δ) {0})

/-- Nonzero module lattices, and inputs of Theorem B (d). -/
abbrev Both.Valid : Both.Query → Prop := Sum.rec Proper DgsQuery.Valid

omit [Supplier] paper in
theorem Both.valid : ∀ q, Both.Within n k q → Both.Valid q
  | .inl _, within => ⟨within.1, within.2.1⟩
  | .inr _, within => within.1

theorem served_both : ∀ q, Both.Valid q → (either (chainOnly stop) dgs q).Sure runLaws.ans ((tryAns.add ⊤) q)
  | .inl y, valid => paper.certifies.stops.sure y valid.1 valid.2
  | .inr _, _ => fun _ _ => trivial

include drawing

theorem seen_both : SeenAs (either (chainOnly stop) dgs) Both.Valid (@TryingDrawing _ (settings T₀) δ) .univ := by
  obtain ⟨τ, trying⟩ := paper.trying
  obtain ⟨τ', drawing⟩ := drawing
  refine ⟨Function.update τ 0 (τ' 0), fun plans book lists =>
    ⟨trying plans book fun n later => ?_, drawing plans book ?_⟩⟩
  · simpa only [Function.update_of_ne later] using lists n trivial
  · rintro _ rfl
    simpa only [Function.update_self] using lists 0 trivial

/-- For Theorem D (a) on tables of words: the calls of both kinds are seen as `TryingDrawing` says. -/
theorem performsTold_both {s ps N L₀ n k} {u : List Bool → Alg Both (List Bool)}
    (run : Machine.Conducts s ps N fun x => (u x).subst (either (chainOnly stop) dgs)) (room : L₀ ≤ s.words ps)
    (asks : ∀ x, (u x).Asks (tryAns.add ⊤) (Both.Within n k)) :
    PerformsTold s.long ps L₀ u (@TryingDrawing _ (settings T₀) δ) :=
  (seen_both paper drawing).performsTold (served_both paper) run room fun x => (asks x).mono Both.valid

end

end ModuleLattices

end QL
