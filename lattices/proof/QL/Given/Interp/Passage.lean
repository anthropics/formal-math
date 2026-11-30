/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Given.Interp.Proc
import QL.Given.Interp.Coin
import QL.Machine.Table.Cost
public import QL.Run.Party.Texts.Coined
public import QLStatement.Base.Tie.Guest.Passage
import Crypto.Machine.Paths
import QL.Text.Party.Laws
import Crypto.Machine.Sober

/-! # The interpreter records the states of the program

`statewise` is the party that the interpreter plays, with a record of the state before each transition and at the end.
Each of its executions is a `Passage` of the program. -/

public section

namespace QL.ProgramTable

open Crypto Prog ITree Cryptography Machine Alg

section
variable {Ω : Type} {Θ : QSig Ω Empty} {S : Interface} (h : ∀ o, BitVec (Θ.inW o) → Text S (BitVec (Θ.outW o)))
  (name : ℕ → Ω) (T : Table) (M : ℕ)

/-- The state is recorded. -/
private def record (s : Config) : Text S Unit := .query (S := S ⊞ markSig) (.inr (enc s.snapshot))

private theorem party_rounds (m n : ℕ) (s : Config) : Process.party (rounds h name T M record m n s) =
    rounds (fun o q => (h o q).party) name T M (fun _ => .ret ()) m n s := by
  have round (s) : Process.party (transit h name T M s) = transit (fun o q => (h o q).party) name T M s := by
    unfold transit
    cases s.pending T <;> simp [transitAt, answer]
  rw [rounds, Process.party_bind, Process.party_iter]
  exact congrArg₂ _ (congrArg (Process.iter · s n) (funext₂ fun _ => round)) rfl

end

/-! ## The run -/

section
variable {Ω E : Type} {ar : Arity Ω Empty} {S : Interface} {D : Display (coinSig ⊞ S) (E ⊕ BinaryTree)}
  {seen : Exchange ar.inLen ar.outLen → List E → Prop}
  {h : ∀ o, BitVec (ar.qsig.inW o) → Text S (BitVec (ar.qsig.outW o))} {name : ℕ → Ω} {num : Ω → ℕ} {T : Table}
  {M : ℕ} {c : Control Ω Empty Unit} {s : Config}

variable (D) in
/-- What `D` shows of a complete execution of a text that draws fair bits. -/
abbrev SeenBy {α : Type} (t : Text S α) (l : List (E ⊕ BinaryTree)) (a : α) : Prop :=
  (t.text.subst Process.noting).Shown D l (some a)

variable (D seen h) in
/-- `D` shows records as they are, and the answers to calls as `seen` says. -/
structure Faithful : Prop where
  note : ∀ v l, D.note v l (some ()) → l = [.inr v]
  call : ∀ o q l a, SeenBy D (h o q) l a → ∃ l', l = l'.map .inl ∧ seen ⟨o, q, a⟩ l'

theorem SeenBy.ret {α : Type} {a b : α} {l} (run : SeenBy D (.ret a) l b) : l = [] ∧ b = a := shown_pure.1 run

private theorem Faithful.record (sees : Faithful D seen h) {l u} (run : SeenBy D (record s) l u) :
    l = [.inr (enc s.snapshot)] := by
  obtain ⟨_, _, _, first, last, rfl⟩ := shown_bind.1 run
  obtain ⟨_, _, l, idle, noted, rfl⟩ := shown_bind.1 first
  obtain ⟨rfl, -⟩ := shown_pure.1 last
  obtain rfl := shown_tick idle
  exact (List.append_nil l).trans (sees.note _ l noted)

variable (K : OracleLaw ar) (M) in
/-- With the answers that `K` gives after `x` the run halts on the fuel, and `M` bits are as many as can be moved in its
time. -/
private def PaidBy (t : Comp ar.qsig (Store × Cost)) (x : Transcript ar) : Prop :=
  ∀ z ∈ (Tape.lawOf K t x).support, ∃ l ∈ z.1, 64 * l.2.steps ≤ M

variable {K : OracleLaw ar} {x : Transcript ar}

/-- The transition and the rest of the run are paid for. -/
private theorem PaidBy.rest {t : Comp ar.qsig (Store × Cost)} {κ : Cost}
    (paid : PaidBy M K (t.map fun l => (l.1, κ + l.2)) x) : 64 * κ.steps ≤ M ∧ PaidBy M K t x := by
  have each z (hz : z ∈ (Tape.lawOf K t x).support) : ∃ l ∈ z.1, 64 * (κ + l.2).steps ≤ M := by
    obtain ⟨_, mem, le⟩ := paid _ (lawOf_map .. ▸ (PMF.mem_support_map_iff ..).2 ⟨z, hz, rfl⟩)
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 mem
    exact ⟨l, hl, le⟩
  obtain ⟨z, hz⟩ := (Tape.lawOf K t x).support_nonempty
  obtain ⟨_, -, first⟩ := each z hz
  exact ⟨le_trans (by simp) first, fun z hz => (each z hz).imp fun _ h => ⟨h.1, le_trans (by simp) h.2⟩⟩

private theorem Sim.paid_silent {n : ℕ} {r} (sim : Sim T num 0 c s) (paid : PaidBy M K (c.tree ar.qsig 0 (n + 1)) x)
    (e : c.next ar.qsig 0 = .done r) : s.need T ≤ M ∧ PaidBy M K (r.1.tree ar.qsig 0 n) x := by
  by_cases hc : c.Final
  · obtain rfl := ITree.done.inj ((Control.next_of_final hc).symm.trans e)
    rw [Control.tree_final hc] at paid ⊢
    exact ⟨by simp [Config.need, (sim.final.1 hc).1], paid⟩
  · rw [Control.tree_succ hc, e] at paid
    exact paid.rest.imp_left (sim.need_le (e ▸ Path.done r)).trans

private theorem Sim.paid_call {n : ℕ} {o q a} {k : _ → _} (sim : Sim T num 0 c s)
    (paid : PaidBy M K (c.tree ar.qsig 0 (n + 1)) x) (e : c.next ar.qsig 0 = .ask (.call o) q fun a => .done (k a))
    (possible : a ∈ (K x o q).support) : s.need T ≤ M ∧ PaidBy M K ((k a).1.tree ar.qsig 0 n) (⟨o, q, a⟩ :: x) := by
  have hc : ¬c.Final := fun hc => nomatch (Control.next_of_final hc).symm.trans e
  rw [Control.tree_succ hc, e] at paid
  exact (PaidBy.rest fun z hz => paid z ((PMF.mem_support_bind_iff ..).2 ⟨a, possible, hz⟩)).imp_left
    (sim.need_le (by rw [e]; exact .ask a (.done _))).trans

variable [DecidableEq Ω]

/-- A program that halts in time with probability one is classical, and its possible runs are in time. -/
private theorem timely_of_prob_eq_one {P : Prog Ω Empty} {ps input} {n m : ℕ}
    (halts : K.prob (m := m) P ps n input ⊤ = 1) : P.classical ∧
      ∀ z ∈ (Tape.lawOf K (P.tree ar.qsig 0 0 (.start ps input) n) []).support, ∃ l ∈ z.1, l.2.steps ≤ n := by
  have classical : P.classical := OracleLaw.classical_of_mean_ne_zero (halts.trans_ne one_ne_zero)
  refine ⟨classical, fun z hz => ?_⟩
  have sure : 1 ≤ K.mean (m := m) P ps n input fun _ => 1 := halts.ge.trans (OracleLaw.mean_mono fun _ => by simp)
  rw [OracleLaw.mean_eq_avg classical, Tape.avg_eq_timely fun _ _ _ _ => 1,
    Tape.worth_eq_lawOf (Prog.Classical.tree classical n)] at sure
  exact (PMF.exists_of_one_le_tsum sure hz).imp fun _ timely => ⟨timely.1, by omega⟩

/-- No qubits. -/
private abbrev bare : QBank := ⟨0, .basis 0⟩

/-- What is kept along the run. -/
private structure Along (T : Table) (num : Ω → ℕ) (K : OracleLaw ar) (M n : ℕ) (c : Control Ω Empty Unit) (s : Config)
    (x : Transcript ar) : Prop where
  sim : Sim T num 0 c s
  sober : Sober c
  due : s.due ≤ M
  paid : PaidBy M K (c.tree ar.qsig 0 n) x

variable (hd : ∀ o, name (num o) = o) (sees : Faithful D seen h)
  (possible : ∀ x o q l a, SeenBy D (h o q) l a → a ∈ (K x o q).support)
include hd sees possible

/-- A transition of the interpreter is a transition of the program. -/
private theorem Along.transit {n l s₁} (along : Along T num K M (n + 1) c s x)
    (run : SeenBy D (transit h name T M s) l s₁) : ∃ c₁ x₁ l', Along T num K M n c₁ s₁ x₁ ∧ l = l'.map .inl ∧
      (∃ O τ, (c₁.cfg bare x₁, τ) ∈ Prog.step ar O nofun (c.cfg bare x)) ∧
      (x₁ = x ∧ l' = [] ∨ ∃ e, x₁ = e :: x ∧ seen e l') := by
  unfold ProgramTable.transit at run
  obtain ⟨r, e, sober⟩ | ⟨o, q, k, e, sober⟩ := along.sober.next (ar := ar)
  · obtain ⟨need, paid⟩ := along.sim.paid_silent along.paid e
    obtain ⟨pending, sim⟩ := along.sim.silent hd along.due e
    obtain ⟨rfl, rfl⟩ := (pending ▸ run).ret
    obtain ⟨τ, step, -⟩ := along.sober.step_silent 0 nofun x e
    exact ⟨_, x, [], ⟨sim need, sober, due_step along.due need, paid⟩, rfl,
      ⟨_, τ, step.symm ▸ List.mem_singleton_self _⟩, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨j, v, pending, rfl, rfl, -, sim⟩ := along.sim.asked hd along.due e
    obtain ⟨_, _, _, answered, last, rfl⟩ := Process.shown_noting_bind (pending ▸ run)
    obtain ⟨l, a, _, asked, read, rfl⟩ := Process.shown_noting_bind answered
    obtain ⟨rfl, rfl⟩ := SeenBy.ret read
    obtain ⟨rfl, rfl⟩ := SeenBy.ret last
    obtain ⟨need, paid⟩ := along.sim.paid_call along.paid e (possible x _ _ l a asked)
    obtain ⟨l', rfl, shown⟩ := sees.call _ _ l a asked
    obtain ⟨τ, step, -⟩ := along.sober.step_call (Function.update 0 _ fun _ _ => a) nofun x e
    rw [Function.update_self] at step
    exact ⟨_, _, l', ⟨sim a, sober a, due_step along.due need, paid⟩,
      by simp, ⟨_, τ, step.symm ▸ List.mem_singleton_self _⟩, .inr ⟨_, rfl, shown⟩⟩

private theorem Along.passes {m n l o} (along : Along T num K M n c s x)
    (run : SeenBy D (rounds h name T M record m n s) l o) :
    ∃ c', Passage seen (c.cfg bare x) l c' ∧ o = some (readBits c'.C.mem (c'.C.aregs 0) m) := by
  unfold rounds at run
  induction n generalizing c s x l with
  | zero =>
    have halted : c.Final := by
      by_contra hc
      obtain ⟨_, ⟨⟩, -⟩ := (Control.tree_zero hc ▸ along.paid) (none, x) ((PMF.mem_support_pure_iff ..).2 rfl)
    obtain ⟨_, _, _, recorded, last, rfl⟩ := Process.shown_noting_bind (u := record s) run
    obtain ⟨rfl, rfl⟩ := SeenBy.ret last
    obtain rfl := sees.record recorded
    obtain ⟨_, -, -, store, -⟩ := along.sim
    refine ⟨_, .last along.sim.snapshot (Control.final_cfg.2 halted), ?_⟩
    simp only [Config.out, along.sim.final.1 halted, ite_true, Control.C_cfg, store.a, store.m]
  | succ n ih =>
    rw [Process.iter_succ', Process.bind_assoc'] at run
    obtain ⟨_, s₁, _, first, rest, rfl⟩ := Process.shown_noting_bind run
    obtain ⟨_, _, _, recorded, moved, rfl⟩ := Process.shown_noting_bind first
    obtain ⟨c₁, x₁, l', later, rfl, ⟨O, τ, step⟩, shown⟩ := along.transit hd sees possible moved
    obtain ⟨c', passage, out⟩ := ih later rest
    exact ⟨c', sees.record recorded ▸ .next along.sim.snapshot step shown passage, out⟩

end

/-! ## Programs with coin and oracle -/

section
variable {I : Type} {A : I → Type} {ans : ∀ x, A x → Prop} {l}

theorem _root_.QL.Common.openly_note {v} (h : (Common.openly ans).note v l (some ())) : l = [.inr v] :=
  h.elim (fun h => nomatch h.2) fun ⟨_, h, _⟩ => h

theorem _root_.QL.Common.openly_coin {ω} (h : (Common.openly ans).call (.inl 1) l (some ω)) :
    l = [.inl (.inl (ω 0))] := by
  obtain ⟨-, ⟨⟩⟩ | ⟨_, rfl, same⟩ := h
  rw [same ω rfl]
  rfl

theorem _root_.QL.Common.openly_query {x y} (h : (Common.openly ans).call (.inr x) l (some y)) :
    ans x y ∧ l = [.inl (.inr ⟨x, y⟩)] := by
  obtain ⟨-, ⟨⟩⟩ | ⟨_, shown, same⟩ := h
  exact same y rfl ▸ shown

end

section
variable {S : Interface} {W : ℕ} (f : BitVec W → Text S (BitVec W)) (P : Prog Names Empty) (ps : List ℕ)
  (input : List Crypto.Word)

/-- `n` transitions of `P` with the records of its states; the coin is tossed, `f` answers the queries, and the output
has `m` bits. -/
noncomputable def statewise (n m : ℕ) : Text S (Option (BitVec m)) :=
  rounds (Θ := askSig W) (withCoin f) askName (table askNumber P).1 (ps.sum + n * 128 + (W + 64)) record m n
    (.start (table askNumber P).2 ps input)

theorem party_statewise (n m : ℕ) :
    (statewise f P ps input n m).party = toProc (withCoin fun q => (f q).party) (askPlayed P ps input W n m) := by
  refine (party_rounds ..).trans ((toProc_itree ..).symm.trans (congrArg (toProc · _) (funext₂ ?_)))
  rintro (_ | _ | ⟨⟨⟩⟩) q
  · simp [withCoin, flipBits]
  · rfl

variable {f P ps input} {E : Type}

/-- If the program halts in time with the answers of `K`, each execution with such answers shows a run of it. -/
theorem Faithful.passage_of_sure {D : Display (coinSig ⊞ S) (E ⊕ BinaryTree)}
    {seen : Exchange (oracleAndCoin W).inLen (oracleAndCoin W).outLen → List E → Prop}
    (sees : Faithful (ar := oracleAndCoin W) D seen (withCoin f)) {n m m' : ℕ} {K : OracleLaw (oracleAndCoin W)}
    (halts : K.prob (m := m') P ps n input ⊤ = 1)
    (possible : ∀ x o q l a, SeenBy D (withCoin f o q) l a → a ∈ (K x o q).support) {l o}
    (run : SeenBy D (statewise f P ps input n m) l o) :
    ∃ c, Passage seen (.start P ps input []) l c ∧
      o = some (readBits c.C.mem (c.C.aregs 0) m) :=
  have ⟨classical, timely⟩ := timely_of_prob_eq_one halts
  have start : Along (table askNumber P).1 askNumber K (ps.sum + n * 128 + (W + 64)) n
      (.root P 0 id 0 (.start ps input)) (.start (table askNumber P).2 ps input) [] :=
    ⟨sim_start (at_table _ P) .., .root classical _, Nat.zero_le _,
      fun z hz => (timely z hz).imp fun _ h => ⟨h.1, by omega⟩⟩
  start.passes askName_askNumber sees possible run

/-- If the program halts in time whatever the answers are, each execution shows a run of it. -/
theorem Faithful.passage {D : Display (coinSig ⊞ S) (E ⊕ BinaryTree)}
    {seen : Exchange (oracleAndCoin W).inLen (oracleAndCoin W).outLen → List E → Prop}
    (sees : Faithful (ar := oracleAndCoin W) D seen (withCoin f)) {n m : ℕ}
    (halts : HaltsWith (oracleAndCoin W) P ps n input) {l o} (run : SeenBy D (statewise f P ps input n m) l o) :
    ∃ c, Passage seen (.start P ps input []) l c ∧
      o = some (readBits c.C.mem (c.C.aregs 0) m) :=
  sees.passage_of_sure (m' := 0) (K := fun _ _ _ => PMF.uniformOfFintype _)
    (by simpa [OracleLaw.prob] using Tape.mean_const halts 1)
    (fun _ _ _ _ _ _ => PMF.mem_support_uniformOfFintype _) run

variable {D : Display (coinSig ⊞ S) ((Bool ⊕ E) ⊕ BinaryTree)}

private theorem SeenBy.flips (coin : ∀ l ω, D.call (.inl 1) l (some ω) → l = [.inl (.inl (ω 0))]) {α : Type}
    (s : List α) {l bits} (run : SeenBy D (s.mapM fun _ => (Process.lift fair : Text S Bool)) l bits) :
    l = bits.map (.inl <| .inl ·) ∧ bits.length = s.length := by
  obtain ⟨L, tosses, rfl, length⟩ := Process.shown_tosses s run
  refine ⟨?_, length⟩
  clear run length
  induction tosses with
  | nil => rfl
  | cons toss _ ih => simp [coin _ _ toss, ih]

/-- A display that shows the tosses. -/
theorem Faithful.of_tosses {seen : Exchange (oracleAndCoin W).inLen (oracleAndCoin W).outLen → List (Bool ⊕ E) → Prop}
    (note : ∀ v l, D.note v l (some ()) → l = [.inr v])
    (coin : ∀ l ω, D.call (.inl 1) l (some ω) → l = [.inl (.inl (ω 0))])
    (word : ∀ w : Crypto.Word, seen ⟨none, (0 : BitVec 0), w⟩ (.ofFn fun i : Fin 64 => .inl (w.getLsbD i)))
    (query : ∀ q l a, SeenBy D (f q) l a → ∃ l', l = l'.map .inl ∧ seen ⟨some none, q, a⟩ l') :
    Faithful (ar := oracleAndCoin W) D seen (withCoin f) := by
  refine ⟨note, ?_⟩
  rintro (_ | _ | ⟨⟨⟩⟩) q l a answered
  · obtain ⟨_, bits, _, flips, last, rfl⟩ := Process.shown_noting_bind answered
    obtain ⟨rfl, rfl⟩ := SeenBy.ret last
    obtain ⟨rfl, length⟩ := SeenBy.flips coin _ flips
    refine ⟨_, ?_, (Subsingleton.elim (α := BitVec 0) q 0).symm ▸ word _⟩
    rw [List.append_nil, List.map_ofFn, ← bitList_word_of_length (b := 64) length, bitList, List.map_ofFn, ← bitList,
      bitList_word_of_length (b := 64) length]
    rfl
  · exact query q l a answered

end

theorem runs_statewise (P : Prog Names Empty) [Tabled askNumber P] {Γ : Ctx} {S : Γ.ι → Interface}
    [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} {W m n : Γ.ι → ℕ} {ps : Γ.ι → List ℕ}
    {input : Γ.ι → List Crypto.Word} (hps : Poly Γ ps) (le : PBd Γ fun i => (ps i).sum) (hi : Poly Γ input)
    (hW : PolyU Γ W) (hm : PolyU Γ m) (hn : PolyU Γ n) {f : ∀ i, BitVec (W i) → Text (S i) (BitVec (W i))}
    (hf : Cryptography.Runs (Γ.ext (fun i => BitVec (W i)) fun _ _ => True) (fun p => (ans p.1).add ⊤) fun p =>
      f p.1 p.2.1) :
    Cryptography.Runs Γ (fun i => (ans i).add ⊤) fun i => statewise (f i) P (ps i) (input i) (n i) (m i) := by
  have tabled : Poly Γ fun _ => table askNumber P := Tabled.poly Γ
  refine runs_rounds tabled.fst tabled.snd hps le hi hm hn (hW.un_add (.un_const 64))
    (fun _ => askSig_le _) (answered_withCoin hW hf) fun {_ φ _} state => ?_
  exact .query (S := fun p => S (φ p) ⊞ markSig) (Poly.sigEnc_inr (Config.snapshot.poly state).enc)
    ⟨_, .const 1, fun _ _ _ => le_rfl⟩

end QL.ProgramTable
