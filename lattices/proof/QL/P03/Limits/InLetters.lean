/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.PartOne.Closing
public import QL.Close.Letters.Close
public import PaperDetails.P03.Rounds
import QL.P03.Limits.InTurn
import QL.Text.Alg.Records.Queries

/-! # Paper 3, the text after Theorem A: one classical program for the rounds `j = 0, 1, 2, …`

The program is told no bound for the rounds. Before the round `j` it has an empty circuit on `j` qubits run. So it
cannot get beyond the round `b` unless some answer has more than `b` bits, and its time is polynomial in the length of
the longest answer. -/

public section

namespace QL

open Alg Common Crypto
open scoped ENNReal

/-- A value that depends on the list of the calls is at most the mean of its largest value over the lists that an
execution with the same output shows. -/
theorem Alg.wp_le_of_shown {S : Interface} {α ω : Type} {E : FnT S (List ω)} {L : Laws S} {ans : AllowedAnswers S}
    {mark : S.Query → ω} {t : Alg S α}
    (calls : ∀ q, t.Asked ans q → ∀ f l, E q f l ≤ L.fn 0 q fun a => ⨆ _ : ans q a, f a (mark q :: l)) (f l) :
    t.wp E 0 f l ≤ t.wp (L.fn 0) 0 fun a =>
      ⨆ (qs) (_ : t.Shown (.queries ans) qs (some a)), f a ((qs.map mark).reverse ++ l) := by
  induction t generalizing l with
  | pure a => exact le_iSup₂_of_le [] ⟨rfl, fun _ e => (Option.some.inj e).symm⟩ le_rfl
  | note v => exact le_iSup₂_of_le (f := fun qs _ => f () ((List.map mark qs).reverse ++ l)) [] rfl le_rfl
  | ask q =>
    exact (calls q rfl f l).trans ((L.good_top 0).le_of_le q fun a _ => iSup_le fun allowed =>
      le_iSup₂_of_le [q] ⟨rfl, fun _ e => Option.some.inj e ▸ allowed⟩ le_rfl)
  | bind t k ih ih' =>
    refine (ih (fun q o => calls q (.inl o)) _ l).trans (wp_mono (L.good_top 0) fun a _ => iSup₂_le fun qs first => ?_)
    refine (ih' a (fun q o => calls q (.inr ⟨a, first.out Display.answers_queries, o⟩)) f _).trans
      (wp_mono (L.good_top 0) fun b _ => iSup₂_le fun qs' rest => ?_)
    exact le_iSup₂_of_le (qs ++ qs') (.inr ⟨_, a, _, first, rest, rfl⟩) (by simp)
  | loop b s ih =>
    let most s l a := ⨆ (qs) (_ : (loop b s).Shown (.queries ans) qs (some a)), f a ((qs.map mark).reverse ++ l)
    refine (wp_loop_le_apply (fun s' l => ⨅ _ : Reach ans b s s', (loop b s').wp (L.fn 0) 0 (most s' l))
      (fun s' l => le_iInf fun reach => ?_) s l).trans (iInf_le _ .refl)
    refine (add_le_add_right ((ih s' (fun q o => calls q ⟨s', reach, o⟩) _ l).trans (wp_mono (L.good_top 0) ?_))
      _).trans (le_wp_loop (L.good_top 0) b _ s')
    rintro (s'' | a) - <;> refine iSup₂_le fun qs one => ?_
    · refine (iInf_le _ (reach.tail (one.out Display.answers_queries))).trans
        (wp_mono (L.good_top 0) fun a _ => iSup₂_le fun qs' rest => ?_)
      exact le_iSup₂_of_le (qs ++ qs') (.more one rest) (by simp)
    · exact le_iSup₂_of_le qs (.last one) le_rfl

namespace P03

/-- The value of the rounds from `j` on, if an output `y` is worth `f y` and no output in `n` rounds is worth `z`. -/
private theorem exists_values {Y : Type} (μ : ℕ → PMF (Option Y)) (f : Y → ℝ≥0∞) (n : ℕ) (z : ℝ≥0∞) :
    ∃ V : ℕ → ℝ≥0∞, V n = z ∧ (∀ j < n, V j = ∑' o, μ j o * o.elim (V (j + 1)) f) ∧
      V 0 = ∑' o, firstOutput μ n o * o.elim z f := by
  induction n generalizing z with
  | zero => exact ⟨fun _ => z, rfl, nofun, (PMF.tsum_pure_mul none fun o => o.elim z f).symm⟩
  | succ n ih =>
    obtain ⟨V, last, step, first⟩ := ih (∑' o, μ n o * o.elim z f)
    refine ⟨Function.update V (n + 1) z, Function.update_self .., fun j hj => ?_, ?_⟩
    · rw [Function.update_of_ne hj.ne]
      obtain early | rfl := (Nat.le_of_lt_succ hj).lt_or_eq
      · rw [Function.update_of_ne (by omega), step j early]
      · rw [Function.update_self, last]
    · rw [Function.update_of_ne (by omega), first, firstOutput, PMF.tsum_bind_mul]
      refine tsum_congr ?_
      rintro (_ | y)
      exacts [rfl, congrArg _ (PMF.tsum_pure_mul (some y) fun o => o.elim z f).symm]

private theorem ofReal_le_of_one_le {Y : Type} {μ : PMF Y} {A : Set Y} {p : ℝ≥0∞}
    (h : 1 ≤ p + .ofReal (1 - μ.prob A)) : .ofReal (μ.prob A) ≤ p := by
  refine ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (le_trans (le_of_eq ?_) h)
  rw [← ENNReal.ofReal_add (μ.pr_nonneg A) (sub_nonneg.2 (μ.pr_le_one A)), add_sub_cancel, ENNReal.ofReal_one]

variable {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Letters G] [Gates.Equipped G]

variable (G) in
/-- The circuit on `j` qubits without steps. -/
private abbrev idle (j : ℕ) : Template G := ⟨j, 0, []⟩

variable (G) in
/-- The round `j`. If the answer for the empty circuit is wrong, the search ends with the output `d`. -/
private noncomputable def round {γ : Type} (t : ℕ → Alg holeSig (Option γ)) (d : γ) (j : ℕ) :
    Alg (Ask (Template G) fun _ => List Bool) (ℕ ⊕ γ) :=
  (query (idle G j)).bind fun o => if o.map List.length = some j then
    ((t j).subst (Hole.trusted · G)).bind fun r => .pure (r.elim (.inl (j + 1)) .inr) else .pure (.inr d)

/-- No answer has more than `b` bits. -/
private def brief (b : ℕ) : AllowedAnswers (askSig (Template G) fun _ => List Bool) :=
  fun _ o => ∀ y ∈ o, bitSize y ≤ b

section
variable {D : Common.QuantumCircuit G} (wf : D.WellFormed)
include wf

/-- The answer to a circuit has one bit for each qubit. -/
private theorem length_answer {T : Template G} (h : T.WellFormed D.inputQubits D.outputQubits) {ν}
    (mem : ν ∈ D.spec G T) {o} (possible : o ∈ ν.support) : ∃ y ∈ o, y.length = T.qubits := by
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  rw [Common.QuantumCircuit.eq_of_mem_spec (E := Letters.env G) wf h mem] at possible
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 possible
  exact ⟨y, rfl, HJob.length_of_law hy⟩

variable {E : FnT (Ask (Template G) fun _ => List Bool) (List (Template G))} {ok : Template G → Prop}
  (below : ∀ T, T.WellFormed D.inputQubits D.outputQubits → ok T → ∀ f l,
    E (.inr T) f l ≤ Letter.askedFn (D.spec G) (.inr T) f l)
include below

/-- A job that is handed over is answered by Born's rule. -/
private theorem wp_trusted {J : HJob} (h : J.WF (mode := HMode.all.gates G) (ph := .none) D.inputQubits D.outputQubits)
    (fine : ok (J.template G)) (f l) : (Hole.trusted J G).wp E 0 f l ≤
      (holeLaws (D.box wf D.blank (Letters.env G))).fn 0 J fun a => ⨆ _ : holeAns J a, f a (J.template G :: l) := by
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  let g a := ⨆ _ : holeAns J a, f a (J.template G :: l)
  let read (o : Option (List Bool)) := List.ofFn (padTo J.w (o.getD []))
  let L := askLaws (fun T => T.qubits * 2 + 1) (D.spec G)
  have born : L.fn 0 (.inr (J.template G)) (fun o => g (read o)) ≤ _ :=
    (refines_trusted (G' := G) rfl (answers_box (E := Letters.env G) wf)).wp J h g
  refine ((below _ h.template fine (fun o => f (read o)) l).trans (iSup₂_le fun ν mem => ?_)).trans born
  refine le_trans ?_ (le_add_self.trans (Laws.le_fn (L := L) (q := .inr (J.template G)) ⟨ν, mem, rfl⟩))
  refine le_trans (PMF.tsum_mul_mono fun o possible => ?_) (PMF.tsum_map_mul ..).ge
  obtain ⟨y, rfl, length⟩ := length_answer wf h.template mem possible
  rw [clip_eq_some.2 ⟨rfl, (leafCount_bits_le _).trans (by simp [length, mul_comm])⟩]
  exact le_iSup_of_le (f := fun _ => f (read (some y)) (J.template G :: l)) List.length_ofFn le_rfl

/-- The value of a round: its output has the law `μ`, and its queries are the empty circuit and those for its jobs. -/
private theorem wp_round {γ : Type} {t : ℕ → Alg holeSig (Option γ)} {d : γ} {j : ℕ} {μ}
    (law : (t j).Dist (holeLaws (D.box wf D.blank (Letters.env G))) μ) (empty : ok (idle G j))
    (jobs : (t j).Asks holeAns fun J =>
      J.WF (mode := HMode.all.gates G) (ph := .none) D.inputQubits D.outputQubits ∧ ok (J.template G)) (f l) :
    (round G t d j).wp E 0 f l ≤ ∑' r, μ r * ⨆ (Js) (_ : (t j).Shown (.queries holeAns) Js (some r)),
      f (r.elim (.inl (j + 1)) .inr) ((Js.map fun J : HJob => J.template G).reverse ++ idle G j :: l) := by
  have formed : (idle G j).WellFormed D.inputQubits D.outputQubits := nofun
  refine (below _ formed empty _ l).trans (iSup₂_le fun ν mem => PMF.tsum_mul_le fun o possible => ?_)
  obtain ⟨y, rfl, length⟩ := length_answer wf formed mem possible
  beta_reduce
  rw [ite_eq_left (show (some y).map List.length = some j from congrArg some length), wp_bind, wp_subst]
  exact (wp_le_of_shown (fun J asked => wp_trusted wf below (jobs J asked).1 (jobs J asked).2) ..).trans_eq (law _)

end

/-- The circuits are well formed, with at most `Q` calls and of size at most `N` in all. -/
private def Paid (D : Common.QuantumCircuit G) (Q N : ℕ) (l : List (Template G)) : Prop :=
  (∀ S ∈ l, S.WellFormed D.inputQubits D.outputQubits) ∧ (l.map Template.calls).sum ≤ Q ∧ (l.map Template.size).sum ≤ N

omit [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Letters G] [Gates.Equipped G] in
private theorem Paid.nil {D : Common.QuantumCircuit G} {Q N} : Paid D Q N [] := ⟨nofun, Nat.zero_le _, Nat.zero_le _⟩

omit [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Letters G] [Gates.Equipped G] in
private theorem Paid.mono {D : Common.QuantumCircuit G} {Q Q' N N' l} (paid : Paid D Q N l) (calls : Q ≤ Q')
    (size : N ≤ N') : Paid D Q' N' l := ⟨paid.1, paid.2.1.trans calls, paid.2.2.trans size⟩

/-- The round `j` raises the calls from `calls j` to `calls (j + 1)`, and likewise the size. -/
private def Pays (D : Common.QuantumCircuit G) {γ : Type} (t : ℕ → Alg holeSig (Option γ)) (calls size : ℕ → ℕ) :
    Prop :=
  ∀ j l Js r, Paid D (calls j) (size j) l → (t j).Shown (.queries holeAns) Js (some r) →
    Paid D (calls (j + 1)) (size (j + 1)) ((Js.map fun J : HJob => J.template G).reverse ++ idle G j :: l)

section
variable {D : Common.QuantumCircuit G} (wf : D.WellFormed) {γ : Type} {t : ℕ → Alg holeSig (Option γ)} {d : γ}
  {μ : ℕ → PMF (Option γ)} (law : ∀ j, (t j).Dist (holeLaws (D.box wf D.blank (Letters.env G))) (μ j))
  (formed : ∀ j, (t j).Asks holeAns
    (HJob.WF (mode := HMode.all.gates G) (ph := .none) D.inputQubits D.outputQubits))
  {calls size : ℕ → ℕ}
include law formed

open _root_.Classical in
/-- An output of the round `j` has been paid for with the price of the rounds up to `j`. -/
private theorem wp_rounds_paid (after : Pays D t calls size) {win : γ → List (Template G) → Prop}
    (won : ∀ j y l, (t j).Out holeAns (some y) → Paid D (calls (j + 1)) (size (j + 1)) l → win y l) :
    (loop (round G t d) 0).wp (Letter.askedFn (D.spec G)) 0 (fun y l => if win y l then 0 else 1) [] = 0 := by
  refine le_zero_iff.1 ((wp_loop_le_apply (fun j l => ⨅ _ : Paid D (calls j) (size j) l, 0)
    (fun j l => le_iInf fun paid => (zero_add _).trans_le ?_) 0 []).trans (iInf_le _ .nil))
  refine (wp_round wf (ok := ⊤) (fun _ _ _ _ _ => le_rfl) (law j) trivial
    (fun A asked => ⟨formed j A asked, trivial⟩) ..).trans (PMF.tsum_mul_le ?_)
  rintro (_ | y) - <;> refine iSup₂_le fun Js run => ?_
  · exact iInf_le _ (after _ _ _ _ paid run)
  · exact le_of_eq (ite_eq_left (won j y _ (run.out Display.answers_queries) (after _ _ _ _ paid run)))

open _root_.Classical in
/-- If the circuits of the rounds up to `J` have at most `n` qubits, no more is lost than in these rounds. -/
private theorem wp_rounds_le (after : Pays D t calls size) {J n : ℕ} (le : J ≤ n)
    (few : ∀ j ≤ J, (t j).Asks holeAns fun A => (A.template G).qubits ≤ n)
    {good : γ → Prop} {win : γ → List (Template G) → Prop}
    (won : ∀ j ≤ J, ∀ y l, good y → Paid D (calls (j + 1)) (size (j + 1)) l → win y l) :
    (loop (round G t d) 0).wp (Letter.shortFn (D.spec G) (4 * n + 2)) 0
      (fun y l => if win y l then 0 else 1) [] ≤ .ofReal (1 - (firstOutput μ (J + 1)).prob {o | ∃ y ∈ o, good y}) := by
  obtain ⟨V, final, step, first⟩ := exists_values μ (fun y => if good y then 0 else 1) (J + 1) 1
  have failure : V 0 = .ofReal (1 - (firstOutput μ (J + 1)).prob {o | ∃ y ∈ o, good y}) := by
    rw [first, ← PMF.pr_compl]
    exact (tsum_congr (by rintro (_ | y) <;> simp)).trans (PMF.tsum_mul_ite _ fun o => ¬∃ y ∈ o, good y)
  let X j l := 1 ⊓ ⨅ _ : j ≤ J + 1 ∧ Paid D (calls j) (size j) l, V j
  refine (wp_loop_le_apply X (fun j l => (zero_add _).trans_le ?_) 0 []).trans
    (inf_le_right.trans ((iInf_le _ ⟨Nat.zero_le _, .nil⟩).trans_eq failure))
  have one : (round G t d j).wp (Letter.shortFn (D.spec G) (4 * n + 2)) 0
      (Sum.elim X fun y l => if win y l then 0 else 1) l ≤ 1 := by
    refine wp_le_one Letter.good_shortFn Letter.shortFn_le_one ?_ l
    rintro (_ | y) l
    exacts [inf_le_left, by dsimp; split <;> simp]
  refine le_inf one (le_iInf fun ⟨reached, paid⟩ => ?_)
  obtain early | rfl := reached.lt_or_eq
  swap
  · exact one.trans final.ge
  have early' := Nat.le_of_lt_succ early
  refine (wp_round wf (ok := (·.qubits ≤ n)) (fun T formed few => Letter.shortFn_le fun ν mem o possible => ?_) (law j)
    (early'.trans le) (fun A asked => ⟨formed j A asked, few j early' A asked⟩) ..).trans
      (le_trans (PMF.tsum_mul_mono ?_) (step j early).ge)
  · obtain ⟨y, rfl, length⟩ := length_answer wf formed mem possible
    have bits := (length_bitsOf_le y).trans (Nat.mul_le_mul_left 2 (leafCount_bits_le y))
    exact ⟨y, rfl, bits.trans (by omega)⟩
  rintro (_ | y) - <;> refine iSup₂_le fun Js run => ?_
  · exact inf_le_right.trans (iInf_le _ ⟨early, after _ _ _ _ paid run⟩)
  · by_cases fine : good y
    · exact (ite_eq_left (won j early' y _ fine (after _ _ _ _ paid run))).trans_le zero_le
    · exact le_trans (by dsimp; split <;> simp) (ite_eq_right fine).ge

/-- The rounds end with a probability of at most `p`, if this holds of the first `n` rounds for every `n`. -/
private theorem wp_rounds_one {p : ℝ≥0∞} (le : ∀ n, ∑' o, firstOutput μ n o * o.elim 0 1 ≤ p) :
    (loop (round G t d) 0).wp (Letter.askedFn (D.spec G)) 0 1 [] ≤ p := by
  let ends (j n : ℕ) : ℝ≥0∞ := ∑' o, firstOutput (fun k => μ (k + j)) n o * o.elim 0 1
  refine (wp_loop_le_apply (fun j _ => ⨆ n, ends j n) (fun j l => (zero_add _).trans_le ?_) 0 []).trans (iSup_le le)
  refine (wp_round wf (ok := ⊤) (fun _ _ _ _ _ => le_rfl) (law j) trivial
    (fun A asked => ⟨formed j A asked, trivial⟩) ..).trans ?_
  have split (z : ℝ≥0∞) : ∑' o, μ j o * o.elim z 1 = μ j none * z + ∑' o, μ j o * o.elim 0 1 := by
    rw [← tsum_ite_eq none (fun _ => μ j none * z), ← ENNReal.tsum_add]
    exact tsum_congr (by rintro (_ | y) <;> simp)
  refine le_trans (PMF.tsum_mul_mono (g := fun o => o.elim (⨆ n, ends (j + 1) n) 1) ?_) ?_
  · rintro (_ | y) - <;> exact iSup₂_le fun _ _ => le_rfl
  rw [split, ENNReal.mul_iSup, ENNReal.iSup_add]
  refine iSup_le fun n => le_iSup_of_le (n + 1) (le_of_eq ?_)
  simp only [ends, firstOutput_succ', PMF.tsum_bind_mul, zero_add, ← split, Nat.add_right_comm _ 1, Nat.add_assoc]
  refine tsum_congr ?_
  rintro (_ | y)
  exacts [rfl, congrArg _ (PMF.tsum_pure_mul (some y) fun o => o.elim 0 1).symm]

end

variable {ι : Type} {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)] {x : ∀ i, α i} {a o : ι → ℕ} {c : ι × ℕ → ℕ}
  {t : ∀ p : ι × ℕ, Alg holeSig (Option (γ p.1))} {d : ∀ i, γ i}

section
variable (h : HFast (told 0 fun p : ι × ℕ => (x p.1, unary p.2)) (mode := HMode.all.gates G) (ph := .none)
    (fun p => a p.1) (fun p => o p.1) (fun p => 2 ^ p.2) c t)
include h

omit [Gates.Lawful G] in
/-- With answers of at most `b` bits there are at most `b + 1` rounds. -/
private theorem brisk_rounds (hd : Poly (.given x) d) :
    Brisk (untoldCtx (fun p : ι × ℕ => 0 + p.2) fun p => x p.1) (fun p => AllowedAnswers.add ⊤ (brief (G := G) p.2))
      fun p => .loop (round G (fun j => t (p.1, j)) (d p.1)) 0 := by
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  let Γ := untoldCtx (fun p : ι × ℕ => 0 + p.2) fun p => x p.1
  have hb : PBd Γ (·.2) := pbd_untold.of_le fun _ => Nat.le_add_left ..
  have hx : Poly Γ fun p => x p.1 := poly_untold
  have answers {Δ : Ctx} {b : Δ.ι → ℕ} {T : Δ.ι → Template G} (hb : PBd Δ b) :
      Small Δ (fun _ => Option (List Bool)) fun p => brief (b p) (T p) := by
    refine .of_le (hb.add (.const 2)) ?_
    rintro p (_ | y) short
    exacts [Nat.le_add_left .., (add_comm ..).le.trans
      (Nat.add_le_add_right ((leafCount_le_length_bitsOf y).trans (short y rfl)) 2)]
  refine .loop_measure (fun p j => j ≤ p.2) (fun p j => p.2 - j) (.const 0) ?_
    (.of_le ((hb.mul (.const 2)).add (.const 1)) fun _ _ le => ?_) (hb.of_le fun _ => Nat.sub_le ..)
    (fun _ => Nat.zero_le _) ?_
  · let Δ := Γ.ext (fun _ => ℕ) fun p j => j ≤ p.2
    have hj : PolyU Δ (·.2.1) := .of_bd .var (hb.weaken.of_le (·.2.2))
    have known : Δ.Le (told 0 fun p : ι × ℕ => (x p.1, unary p.2)) fun p => (p.1.1, p.2.1) :=
      ((Poly.un_const 0).mk (hx.weaken.mk (.unary hj))).le_given
    have jobs := h.brisk.le known
    have hJ : Poly (Δ.query (fun _ => holeSig) fun p J => (t (p.1.1, p.2.1)).Asked holeAns J)
      fun p => (p.2.1 : HJob) := .var
    have handed : Brisk Δ (fun p => AllowedAnswers.add ⊤ (brief (G := G) p.1.2)) fun p =>
        (t (p.1.1, p.2.1)).subst (Hole.trusted · G) :=
      jobs.subst (.bind (.ask ((PolyT.const _).cons hJ.hjob_template) (answers hb.weaken.weaken))
        (.pure (.list_pad (HJob.polyU_w hJ).weaken (Poly.var.option_getD .nil) (.const false))))
        (fun _ J _ => sure_trusted J) fun _ _ => trivial
    have empty : Poly Δ fun p => idle G p.2.1 :=
      ((Poly.unary hj).mk (.const (unary 0, ([] : List Unit)))).of_enc fun _ => rfl
    have default : Poly Δ fun p => d p.1.1 := hd.le hx.weaken.le_given
    refine .bind (.ask ((PolyT.const _).cons empty) (answers hb.weaken)) ?_
    refine .ite (by poly) (.bind handed.weaken.weakenSub (.pure (by poly))) (.pure (by poly))
  · exact (leafCount_nat_le _).trans (by have := (Nat.size_le.2 Nat.lt_two_pow_self).trans le; omega)
  · rintro p j j' - ⟨o, short, out⟩
    beta_reduce at out
    split_ifs at out with length
    · obtain ⟨_ | _, -, ⟨⟩⟩ := out
      obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.1 length
      have := (length_lt_leafCount y).trans_le ((leafCount_le_length_bitsOf y).trans (short y rfl))
      omega
    · cases out

omit [Gates.Lawful G] in
/-- The number of qubits of the circuits, and their size in all. -/
private theorem exists_sizes : ∃ e, ∀ i j, let y := bitSize (x i) + j + 2
    ((t (i, j)).Asks holeAns fun J => (J.template G).qubits ≤ y ^ e) ∧
      ∀ Js r, (t (i, j)).Shown (.queries holeAns) Js (some r) →
        (Js.map fun J : HJob => (J.template G).size).sum + 2 * j ≤ 2 ^ j * y ^ e := by
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  obtain ⟨e₁, cost⟩ := h.exists_cost_le
  have hJ : Poly ((told 0 fun p : ι × ℕ => (x p.1, unary p.2)).query (fun _ => holeSig)
    fun p J => (t p).Asked holeAns J) fun p => (p.2.1 : HJob) := .var
  obtain ⟨F, hF, qubits⟩ := (polyU_template_w (hJ.hjob_template (G := G))).bd.of_ext h.brisk.asks
  obtain ⟨e₂, few⟩ := hF.exists_le
  refine ⟨2 * (e₁ + e₂) + 2, fun i j => ?_⟩
  intro y
  have base : 1 + leafCount (x i, unary j) + 2 ≤ y ^ 2 := by
    have short : leafCount (x i) ≤ bitSize (x i) := leafCount_le_length_bitsOf _
    have leaves : leafCount (x i, unary j) = leafCount (x i) + (j + 1) := congrArg _ (leafCount_unary j)
    have pos : 0 < leafCount (x i) := BinaryTree.size_pos _
    nlinarith [show y = bitSize (x i) + j + 2 from rfl]
  have power {z n} (hz : z ≤ 1 + leafCount (x i, unary j) + 2) (le : n ≤ e₁ + e₂) : z ^ n ≤ y ^ (2 * (e₁ + e₂)) :=
    (Nat.pow_le_pow_left (hz.trans base) n).trans ((pow_mul ..).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  refine ⟨fun J asked => (qubits _ J asked).trans ((few _).trans ((power le_rfl (Nat.le_add_left ..)).trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..)))), fun Js r run => ?_⟩
  have size : _ ≤ 2 ^ j * _ := (run.sum_le_total ((total_size_template_le (G' := G)).trans (cost _))).trans
    (Nat.mul_le_mul_left _ (power (Nat.add_le_add_right (Nat.le_add_left ..) 2) (Nat.le_add_right ..)))
  have one : 1 ≤ 2 ^ j * y ^ (2 * (e₁ + e₂)) := Nat.succ_le_of_lt (by positivity)
  have square : 2 * j + 1 ≤ y ^ 2 := by nlinarith [show y = bitSize (x i) + j + 2 from rfl]
  rw [pow_add, ← mul_assoc]
  nlinarith

end

open _root_.Classical in
/-- CLOSING for rounds `j = 0, 1, …`, the round `j` having `2 ^ j` steps: one classical program, which is told no bound
for the rounds, generates the circuits. `d` is its output if the oracle does not run the circuits. -/
theorem exists_stopsWithCalls {𝒢 : GateSet} [Gates.Lawful 𝒢.Gate] [Letters 𝒢.Gate] [Gates.Equipped 𝒢.Gate]
    [Enc.Injective 𝒢.Gate] [∀ i, Enc.Injective (γ i)] {C : ι → Common.QuantumCircuit 𝒢.Gate}
    (h : HFast (told 0 fun p : ι × ℕ => (x p.1, unary p.2)) (mode := HMode.all.gates 𝒢.Gate) (ph := .none)
      (fun p => (C p.1).inputQubits) (fun p => (C p.1).outputQubits) (fun p => 2 ^ p.2) c t)
    (wf : ∀ i, (C i).WellFormed) (hd : Poly (.given x) d) :
    ∃ (R : OracleProgram) (e : ℕ), ∀ i,
      (∀ μ : ℕ → PMF (Option (γ i)),
        (∀ j, (t (i, j)).Dist (holeLaws ((C i).box (wf i) (C i).blank (Letters.env 𝒢.Gate))) (μ j)) →
        (∀ J good (Q : ℝ), (((List.range (J + 1)).map fun j => c (i, j)).sum : ℕ) ≤ Q →
          StopsWithCalls R Q e J (x i) (C i) good ((firstOutput μ (J + 1)).prob {o | ∃ y ∈ o, good y})) ∧
        ∀ p, (∀ J, (firstOutput μ (J + 1)).prob {o | o.isSome} ≤ p) → HaltsWithCallsAtMost R (x i) (C i) p) ∧
      (∀ Q : γ i → ℕ,
        (∀ j y, (t (i, j)).Out holeAns (some y) → ((List.range (j + 1)).map fun j => c (i, j)).sum ≤ Q y) →
        SpendsByOutput R (x i) (C i) Template.calls Q) ∧
      ∀ Q : γ i → ℕ, (∀ j y, (t (i, j)).Out holeAns (some y) → 2 ^ j * (bitSize (x i) + j + 2) ^ e ≤ Q y) →
        SpendsByOutput R (x i) (C i) Template.size Q := by
  let withGates := HMode.all.gates 𝒢.Gate
  let withoutT := Phase.none
  obtain ⟨s, stops⟩ := exists_stopper (u := 0) (ans := fun _ => brief)
    (t := fun i => loop (round 𝒢.Gate (fun j => t (i, j)) (d i)) 0)
    (brisk_rounds (a := (C · |>.inputQubits)) (o := (C · |>.outputQubits)) h hd) (.list .bool) fun _ _ _ => nofun
  obtain ⟨n, sizes⟩ := exists_sizes (a := (C · |>.inputQubits)) (o := (C · |>.outputQubits)) h
  refine ⟨s.1.oracle, (n + 4) * s.2 + n + 1, fun i => ?_⟩
  replace stops := stops i ((C i).spec 𝒢.Gate) fun _ _ _ _ _ _ _ => id
  let calls j := ((List.range j).map fun j => c (i, j)).sum
  let size j := 2 ^ j * (bitSize (x i) + j + 1) ^ n
  have after : Pays (γ := γ i) (C i) (fun j => t (i, j)) calls size := fun j l Js r before run => by
    have called := run.sum_le_total (h.calls (i, j))
    have large := (sizes i j).2 Js r run
    refine ⟨List.forall_mem_append.2 ⟨fun S hS => ?_, List.forall_mem_cons.2 ⟨nofun, before.1⟩⟩, ?_, ?_⟩
    · obtain ⟨J, hJ, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hS)
      exact (h.wf (i, j) J (run.asked hJ)).template
    · simpa [calls, List.range_succ, List.sum_reverse, Function.comp_def, HJob.calls_template, add_comm,
        show (idle 𝒢.Gate j).calls = 0 from rfl] using Nat.add_le_add before.2.1 called
    · have earlier := before.2.2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) n))
      simp only [List.map_append, List.map_reverse, List.map_map, List.sum_append, List.sum_reverse, List.map_cons,
        List.sum_cons, Function.comp_def, show (idle 𝒢.Gate j).size = 2 * j from rfl]
      rw [show size (j + 1) = 2 * (2 ^ j * (bitSize (x i) + j + 2) ^ n) by rw [← mul_assoc, ← pow_succ']; rfl]
      exact (add_assoc ..).ge.trans ((Nat.add_le_add large earlier).trans_eq (two_mul _).symm)
  have late {j J} (le : j ≤ J) : size (j + 1) ≤ 2 ^ J * (bitSize (x i) + J + 2) ^ ((n + 4) * s.2 + n + 1) :=
    calc _ = 2 ^ j * ((bitSize (x i) + j + 2) ^ n * 2) := by ring
      _ ≤ 2 ^ J * ((bitSize (x i) + J + 2) ^ n * (bitSize (x i) + J + 2)) := by gcongr; omega
      _ ≤ _ := Nat.mul_le_mul_left _ ((pow_succ ..).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have total := Common.QuantumCircuit.total_spec (wf i) 𝒢.Gate
  have spends {p} {Q : γ i → ℕ} (won : ∀ j y l, (t (i, j)).Out holeAns (some y) →
      Paid (C i) (calls (j + 1)) (size (j + 1)) l → (l.map p).sum ≤ Q y) : SpendsByOutput s.1.oracle (x i) (C i) p Q :=
    have law j := (h.exists_dist (i, j) ((C i).box (wf i) (C i).blank (Letters.env 𝒢.Gate))).choose_spec
    fun K speaks T => by
      have never := ((stops K speaks fun y l => (l.map p).sum ≤ Q y).2 T T).trans_eq
        (wp_rounds_paid (wf i) law (fun j => h.wf (i, j)) after won)
      refine le_zero_iff.1 (le_trans (OracleLaw.prob_mono ?_) never)
      rintro _ ⟨y, out, lost⟩ _ same
      rwa [← same y out]
  refine ⟨fun μ law => ⟨fun J good Q hQ => ⟨total, fun K speaks => ?_⟩, fun p le K speaks T => ?_⟩,
    fun Q hQ => spends fun j y l out paid => paid.2.1.trans (hQ j y out),
    fun Q hQ => spends fun j y l out paid => paid.2.2.trans ((late le_rfl).trans (hQ j y out))⟩
  swap
  · have ends := (stops K speaks fun _ _ => False).2 0 T
    simp only [and_false, exists_false, not_false_eq_true, implies_true, ite_false] at ends
    refine ends.trans (wp_rounds_one (d := d i) (wf i) law (fun j => h.wf (i, j)) ?_)
    rintro (_ | n)
    · exact (PMF.tsum_pure_mul ..).trans_le zero_le
    · refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (le n))
      exact (tsum_congr (by rintro (_ | y) <;> simp)).trans (PMF.tsum_mul_ite _ fun o : Option _ => o.isSome)
  obtain ⟨y, hy⟩ : ∃ y, y = bitSize (x i) + J + 2 := ⟨_, rfl⟩
  have large : y ≤ y ^ (n + 1) := Nat.le_self_pow n.succ_ne_zero y
  have base : bitSize (x i) + 0 + (4 * y ^ (n + 1) + 2) + 4 ≤ y ^ (n + 4) :=
    calc _ ≤ y ^ (n + 1) * 2 ^ 3 := by omega
      _ ≤ y ^ (n + 1) * y ^ 3 := by gcongr; omega
      _ = _ := (pow_add ..).symm
  have time : (bitSize (x i) + 0 + (4 * y ^ (n + 1) + 2) + 4) ^ s.2 ≤ y ^ ((n + 4) * s.2 + n + 1) :=
    (Nat.pow_le_pow_left base _).trans ((pow_mul ..).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have lost := wp_rounds_le (d := d i) (wf i) law (fun j => h.wf (i, j)) after (n := y ^ (n + 1)) (by omega)
    (fun j le A asked => ((sizes i j).1 A asked).trans ((Nat.pow_le_pow_left (by omega) n).trans
      (Nat.pow_le_pow_right (by omega) n.le_succ)))
    (win := fun z l => good z ∧ Paid (C i) ⌊Q⌋₊ _ l) fun j le z l fine paid => ⟨fine, paid.mono
      ((((List.range_sublist.2 (Nat.succ_le_succ le)).map _).sum_le_sum fun _ _ => Nat.zero_le _).trans
        (Nat.le_floor hQ)) (late le)⟩
  subst hy
  exact (ofReal_le_of_one_le (((stops K speaks _).1 _ _ time).trans (add_le_add_right lost _))).trans
    (OracleLaw.prob_mono fun r ⟨z, l, won, out, asked⟩ => ⟨⟨z, won.1, out⟩, l, asked, won.2⟩)

end P03

end QL
