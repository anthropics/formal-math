/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Control
public import QLStatement.Base.Tie.Given.Unbounded
import QL.Close.Words.Untold
import QL.Consistency.Runs.Refused
import QL.Quantum.Listing.Units.Stepwise
import QL.Quantum.Uniform.Staged.QForms

/-! # A circuit or a template that is run gate by gate applies the operator of the circuit or the template -/

public section

namespace QL.Consistency

open Crypto Matrix Common Staged

private theorem mat_wordwise {n : ℕ} (l : List (List (Placed n))) : (wordwise l).mat = circuitOperator l.flatten := by
  induction l with
  | nil => ext; simp [wordwise, circuitOperator, funMatrix_apply, one_apply]
  | cons u l ih => simp [wordwise, holdsBits, circuitOp_append, ih]

/-- While the qubits that stand for the input register are blank, the circuit in `PolyQuantumProgram.Follows` is the one
step of `QuantumCircuit.socket`. -/
theorem mat_byWords_gates (C : Common.QuantumCircuit) (x) (y y' : Fin C.outputQubits → Bool)
    (h h' : BitVec C.otherQubits) :
    ((C.byWords (C.gates.map ([·]))).circuit x).mat (y, h, fun _ => false) (y', h', fun _ => false) =
      (C.socket.circuit x).mat (y, h) (y', h') := by
  have gates : (C.gates.map ([·])).flatten = C.gates := by rw [← List.flatMap_def, List.flatMap_singleton']
  simp [QuantumCircuit.byWords, QuantumCircuit.socket, mat_wordwise, gates, mul_apply, funMatrix_apply]

variable {C : Common.QuantumCircuit} {w r : ℕ}

variable (C) in
/-- `C.socket`, its register being written out. -/
private noncomputable abbrev copy : Socket C.inputQubits C.outputQubits := ⟨BitVec C.otherQubits, 0, C.socket.circuit⟩

variable (C w r) in
/-- The qubits as a word. -/
private def words : (Fin w → Bool) × (Fin r → BitVec C.otherQubits) ≃ BitVec w × (Fin r → BitVec C.otherQubits) :=
  .prodCongr (bitsEquiv w).symm (.refl _)

/-- A step applies what its gates apply. -/
private theorem mat_staged_box [HMode] [Phase] {a o : ℕ} {β : HBox a o} (env : β.env = .trivial)
    {s : Template.Step w r} (wf : ∀ g ∈ s.hgates, g.WF a o) (p q : (Fin w → Bool) × (Fin r → β.W)) :
    (s.staged ((Plug.single β).socket a o)).mat p q = (HCirc.of s.hgates).act β (Amp.ket q) p := by
  have carries := Stepwise.carries_step (rev := False) (Plug.good_single (β := β))
    (fun g ψ y h => g.act_hgates _ ψ y h (Plug.box_single.symm ▸ env)) wf
  obtain ⟨F, z, supp, places, run⟩ := (Acts.fuse_forward carries).run () q _ rfl
  let D : HCirc (Fin w) (Fin r) := .of s.hgates
  have boxed {β' : HBox a o} (e : β' = β) : HEq (D.act β') (D.act β) := e ▸ .rfl
  have placed b (hb : b ∈ F) : z b = b := (congrArg Prod.snd (Option.some.inj (places b hb))).symm
  rw [Plug.run_list (HCirc.all_of.2 wf), Finset.sum_congr (s₁ := F) rfl fun b hb => by rw [placed b hb],
    Finset.sum_subset F.subset_univ fun b _ hb => by rw [not_not.1 (mt (supp b) hb), zero_smul]] at run
  have single := LinearMap.congr_fun (eq_of_heq (boxed (β' := (Plug.single β).box a o) Plug.box_single)) (Amp.ket q)
  exact .trans (by simp [Amp.ket, Pi.single_apply]) (congrFun (single.symm.trans run) p).symm

private theorem mat_staged (hC : C.WellFormed) [HMode] [Phase] {s : Template.Step w r}
    (wf : ∀ g ∈ s.hgates, g.WF C.inputQubits C.outputQubits) :
    (s.staged (copy C)).mat = (s.matrix C).submatrix (words C w r) (words C w r) := by
  ext p q
  let β := C.box hC C.blank .trivial
  have text : C.socket.circuit = (Plug.single β).text :=
    funext fun x => congrArg (fun U => named 0 (step U)) (Plug.widen_self β x).symm
  have steps := congrFun (Template.act_steps hC C.blank (l := [s]) (by simpa using wf) (Amp.ket q)) (words C w r p)
  rw [List.flatMap_singleton] at steps
  have start : (fun u => Amp.ket q ((words C w r).symm u)) = Pi.single (words C w r q) 1 :=
    funext fun u => by simp [Amp.ket, Pi.single_apply, Equiv.symm_apply_eq]
  calc _ = (s.staged ((Plug.single β).socket C.inputQubits C.outputQubits)).mat p q :=
        congrArg (fun c => (s.staged ⟨BitVec C.otherQubits, 0, c⟩).mat p q) text
    _ = (HCirc.of s.hgates).act β (Amp.ket q) p := mat_staged_box (β := β) rfl wf p q
    _ = (s.matrix C *ᵥ fun u => Amp.ket q ((words C w r).symm u)) (words C w r p) :=
        (congrArg _ ((words C w r).symm_apply_apply p).symm).trans steps
    _ = _ := by simp [start]

private theorem mat_stages (hC : C.WellFormed) [HMode] [Phase] {l : List (Template.Step w r)}
    (wf : ∀ g ∈ l.flatMap Template.Step.hgates, g.WF C.inputQubits C.outputQubits) {seen} (idle : seen.mat = 1) (ψ) :
    (Template.stages (copy C) seen l).mat *ᵥ (ψ ∘ words C w r) =
      l.foldl (fun ψ s => s.matrix C *ᵥ ψ) ψ ∘ words C w r := by
  induction l generalizing ψ with
  | nil =>
    funext p
    simp [Template.stages, mulVec, dotProduct, funMatrix_apply]
  | cons s l ih =>
    rw [List.flatMap_cons, List.forall_mem_append] at wf
    rw [Template.stages, mat_seq, mat_seq, idle, Matrix.mul_one, ← mulVec_mulVec, mat_staged hC wf.1,
      submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    exact ih wf.2 _

/-- With copies of `C`, `Template.socket` applies the operators of the steps (as in `Template.prob`) to the input, the
output and the other qubits, in this order. -/
theorem mat_socket (hC : C.WellFormed) {a' o' n : ℕ} {blocks}
    (wf : Template.WellFormed ⟨a' + o' + n, r, blocks⟩ C.inputQubits C.outputQubits) (x p q) :
    let T : Template := ⟨a' + o' + n, r, blocks⟩
    let join (p : (Fin o' → Bool) × (Fin n → Bool) × (Fin r → BitVec C.otherQubits)) :=
      (BitVec.ofFnLE (Fin.append (Fin.append x p.1) p.2.1), p.2.2)
    ((Template.socket C.socket T.steps).circuit x).mat p q =
      T.steps.foldl (fun ψ s => s.matrix C *ᵥ ψ) (Pi.single (join q) 1) (join p) := by
  intro T join
  let _ : HMode := ⟨True, ⊥, False⟩
  let _ := Phase.all
  let bits (p : (Fin o' → Bool) × (Fin n → Bool) × (Fin r → BitVec C.otherQubits)) :=
    (Fin.append (Fin.append x p.1) p.2.1, p.2.2)
  have run := congrFun (mat_stages hC (HCirc.all_of.1 wf.job)
    (seen := holdsBits (fun p i => p.1 (.natAdd _ i)) ⨾ cleanBut (·.1) (·.2)) (by simp [holdsBits])
    (Pi.single (words C _ r (bits q)) 1)) (bits p)
  refine .trans ?_ run
  have restricted (M : Matrix _ _ ℂ) p q : ((funMatrix bits)ᴴ * M * funMatrix bits) p q = M (bits p) (bits q) := by
    simp [mul_apply, funMatrix_apply]
  change ((Template.socket (copy C) T.steps).circuit x).mat p q = _
  simpa [Template.socket, through, mulVec, dotProduct, Pi.single_apply] using restricted _ p q

/-! ## Templates that are written out and applied by words -/

section
variable {G : Type} [Gates G] [Gates.Matrices G] {δ : ℝ} {W : WordTable G δ}

/-- The measurements among the acts: the qubit and the outcome. -/
@[expose] def measurements (l : List QAct) : List (ℕ × Bool) := l.filterMap fun | .read i b => some (i, b) | _ => none

private theorem measurements_steps {n : ℕ} {l : List (Density.Step n G)} {steps} (h : List.Forall₂ W.Spells l steps) :
    measurements steps.flatten = [] := by
  induction h with
  | nil => rfl
  | @cons step _ _ _ first _ ih =>
    rcases step with g | g | i
    · simpa [measurements, show _ = W.acts false g from first, WordTable.acts] using ih
    · simpa [measurements, show _ = W.acts true g from first, WordTable.acts] using ih
    · exact first.elim

/-- In a run of `R` the qubits `R.out` are measured, with the outcomes `y`, and no others. -/
theorem measurements_of_runs {a : ℕ} {R : Density.Routine a G} {y l} (h : W.Runs R y l) :
    measurements l = (R.out.map Fin.val).zip y := by
  obtain ⟨n, steps, -, applied, -, rfl⟩ := h
  have reads (out : List (Fin (a * R.copyCount + R.zeroQubits))) (y : List Bool) :
      measurements (List.zipWith (fun i => .read i.1) out y) = (out.map Fin.val).zip y := by
    induction out generalizing y with
    | nil => rfl
    | cons i out ih => cases y <;> simp_all [measurements]
  have none := measurements_steps applied
  have all := reads R.out y
  simp only [measurements] at none all
  simp [measurements, none, all]

variable [Enc G] {Z : Glue G} {D : Common.QuantumCircuit G} {V : ℕ}

/-- No event is carried out by doing nothing. -/
theorem ne_nil_of_carriedOut {s : Event (oracleAndCoin V)} {part} (h : W.CarriedOut Z D s part) : part.events ≠ [] := by
  rcases s with ⟨_ | _ | ⟨⟨⟩⟩, q, x⟩ | x | a
  · obtain rfl : part = _ := h
    simp [WordTable.tossing]
  · obtain ⟨T, R, y, acts, -, -, ⟨n, steps, -, -, -, rfl⟩, -, rfl⟩ := h
    simp
  · obtain rfl : part = _ := h
    simp
  · exact h.elim

/-- The answer to the query for `T` consists of measured outcomes, one for each qubit of `T`; its calls count. -/
theorem measured_of_carriedOut {q x part} (h : W.CarriedOut Z D (V := V) (.call ⟨some none, q, x⟩) part) :
    ∃ (T : Template G) (acts : List QAct), IsQuery q T ∧ part.events = acts.map .act ∧ part.copies = T.calls ∧
      (measurements acts).length = T.qubits ∧ x = Common.word V (bitsOf ((measurements acts).map (·.2))) := by
  obtain ⟨T, R, y, acts, asked, copies, runs, answer, rfl⟩ := h
  have measured := measurements_of_runs runs
  obtain ⟨-, -, -, -, len, -⟩ := runs
  have out : R.out.length = T.qubits := by simpa using congrArg List.length copies.measured
  refine ⟨T, acts, asked, rfl, rfl, by simp [measured, len, out], ?_⟩
  rw [measured, answer, List.map_snd_zip (by simp [len])]

variable {α γ : Type} [Enc α] [Enc γ] {P' : PolyQuantumProgram} {P : PolyOracleProgram} {e Q N : ℕ} {x : α} {ε : ℝ}
  {Φ : PMF (Option γ) → Prop}

/-- If `P` follows the printed algorithm `A` and `P'` applies the circuits of `P`, then `P'` shows an execution of the
text of `A` in which each call is a run of its template, by the words of one table. -/
theorem shown_of_applies {A : Printed (Option γ)} (applies : P'.Applies e Z P x D Q N ε Φ)
    (follows : P.Follows D 0 x A G) :
    ∃ s out, A D.socket s ∧ ∀ κ input, Gives κ input x → ∃ δ ≥ 0, ∃ W : WordTable G δ,
      Executes .empty ⊤ [κ, D.size] (input ++ listing (5 + e) (sizeWords D.size + e) D.lines) P'.prog
        (W.carrying Z D Q ε (s.text.Shown (templateDisplay G D s.circuit out (P.width κ 0))))
        (m := P'.width κ 0) (orFailure Says) := by
  obtain ⟨s, printed, out, behaves⟩ := follows
  refine ⟨s, out, printed, fun κ input given => ?_⟩
  obtain ⟨-, δ, nonneg, W, carried⟩ := applies κ input given
  exact ⟨δ, nonneg, W, carried _ (behaves κ input given)⟩

/-- What is carried out without an event has no event. -/
private theorem shown_nil_of_carrying {β : Type} {B : Behavior (Sight (oracleAndCoin V)) β} {o}
    (h : W.carrying Z D Q ε B [] o) : B [] o := by
  obtain ⟨l₀, parts, each, events, -, -, shown⟩ := h
  cases each with
  | nil => exact shown
  | cons first _ => exact (ne_nil_of_carriedOut first (List.append_eq_nil_iff.1 events.symm).1).elim

/-- The empty program applies the circuits of `P` only if all that `P` executes can be executed without an event. -/
theorem shown_nil_of_applies (applies : P'.Applies e Z P x D Q N ε Φ) (empty : P'.prog = .nil) {κ input}
    (given : Gives κ input x) {B : Behavior (Sight (oracleAndCoin (P.width κ 0))) (Option γ)}
    (executes : Executes _ ⊤ [κ, 0] input P.prog B (m := P.width κ 0) (orFailure Says)) : ∃ o, B [] (some o) := by
  obtain ⟨-, δ, -, W, carried⟩ := applies κ input given
  exact (Executes.of_nil (empty ▸ carried B executes)).imp fun _ => shown_nil_of_carrying

/-! ## Rounds without a bound -/

/-- The output of `Behavior.inTurn` is that of a round `J`, whose events come last; all earlier rounds have failed. -/
theorem first_of_inTurn {E β : Type} {B : ℕ → Behavior E (Option β)} {l y} (h : Behavior.inTurn B l (some y)) :
    ∃ J, (∀ j < J, ∃ l', l' <:+: l ∧ B j l' (some none)) ∧ ∃ l', l' <:+ l ∧ B J l' (some (some y)) := by
  suffices ∀ i l o, Behavior.Rounds (fun j l o => ∃ o', B j l o' ∧ o = o'.map (·.elim (.inl (j + 1)) .inr)) i l o →
      o = some y → ∃ J ≥ i, (∀ j, i ≤ j → j < J → ∃ l', l' <:+: l ∧ B j l' (some none)) ∧
        ∃ l', l' <:+ l ∧ B J l' (some (some y)) by
    obtain ⟨J, -, failed, found⟩ := this 0 l _ h rfl
    exact ⟨J, fun j => failed j j.zero_le, found⟩
  intro i l o rounds out
  induction rounds with
  | within | ended => cases out
  | @last i l a round =>
    obtain ⟨_ | _ | a, shown, ⟨⟩⟩ := round
    cases out
    exact ⟨i, le_rfl, fun j le lt => absurd le lt.not_ge, l, List.suffix_rfl, shown⟩
  | @more i l i' l' o round _ ih =>
    obtain ⟨_ | _ | a, shown, ⟨⟩⟩ := round
    obtain ⟨J, later, failed, last, suffix, found⟩ := ih out
    refine ⟨J, Nat.le_of_succ_le later, fun j le lt => ?_, last, suffix.trans (List.suffix_append ..), found⟩
    obtain rfl | lt' := le.eq_or_lt
    · exact ⟨l, (List.prefix_append ..).isInfix, shown⟩
    · obtain ⟨part, inside, shown⟩ := failed j lt' lt
      exact ⟨part, inside.trans (List.suffix_append ..).isInfix, shown⟩

variable {calls : ℕ → ℕ} {errors : ℕ → ℝ}

/-- If `P`, given `j`, follows the printed algorithm `A j`, and `P'` applies the circuits of `P` in turn, then `P'`
shows executions of the texts of `A 0, A 1, …` in turn, in which each call is a run of its template. -/
theorem shown_of_appliesInTurn {A : ℕ → Printed (Option γ)} (applies : P'.AppliesInTurn γ e Z P x D calls errors)
    (follows : ∀ j, P.Follows D 0 (x, unary j) (A j) G) :
    ∃ (s : ℕ → Script (Option γ)) (out : ∀ _ _, List Bool → _), (∀ j, A j D.socket (s j)) ∧
      ∀ κ input, Gives κ input x → ∃ δ : ℕ → ℝ, 0 ≤ δ ∧ ∃ W : ∀ j, WordTable G (δ j), ∀ w,
        Executes .empty ⊤ [κ, D.size] (input ++ listing (5 + e) (sizeWords D.size + e) D.lines) P'.prog
          (.inTurn fun j => ((W j).carrying Z D (calls j) (errors j)
            ((s j).text.Shown (templateDisplay G D (s j).circuit (out j) (P.width (κ + (j + 1)) 0)))).framed)
          (m := w) fun r (y : γ) => bitSize y < w → Says r y := by
  choose s printed behaves using follows
  choose out behaves using behaves
  refine ⟨s, out, printed, fun κ input given => ?_⟩
  obtain ⟨δ, nonneg, W, carried⟩ := applies κ input given
  exact ⟨δ, nonneg, W, carried _ fun j => behaves j _ _ (given.paired j)⟩

/-- The empty program applies the circuits of `P` in turn only if some round can succeed without an event. -/
theorem shown_nil_of_appliesInTurn (applies : P'.AppliesInTurn γ e Z P x D calls errors) (empty : P'.prog = .nil)
    {κ input} (given : Gives κ input x) {B : ℕ → ∀ W, Behavior (Sight (oracleAndCoin W)) (Option γ)}
    (behaves : ∀ j, P.Behaves 0 (x, unary j) (fun _ => ⊤) (B j)) : ∃ j W y, B j W [] (some (some y)) := by
  obtain ⟨δ, -, W, carried⟩ := applies κ input given
  obtain ⟨y, shown⟩ := Executes.of_nil (empty ▸ carried _ (fun j => behaves j _ _ (given.paired j)) 0)
  obtain ⟨j, -, l, suffix, first, rest, split, -, last⟩ := first_of_inTurn shown
  obtain rfl : rest = [] := (List.append_eq_nil_iff.1 (split ▸ List.suffix_nil.1 suffix)).2
  exact ⟨j, _, y, shown_nil_of_carrying last⟩

end

end QL.Consistency
