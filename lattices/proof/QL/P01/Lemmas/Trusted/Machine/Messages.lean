/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Descent.Towers
public import QL.P01.Lemmas.Trusted.Machine.Sizes
import QL.Run.Texts.Records
import QL.Poly.Given.Held
public import QL.P01.Zero.Trusted.Approx

/-! # Algorithms with a sampling oracle and a rank-two oracle on the trusted machine -/

public section

namespace QL.Part3

open Alg Common ModuleLattices _root_.QL.RankTwo
open scoped ENNReal

variable {k cs ca : ℕ} {a₀ : ℚ}

/-! ## Messages -/

private noncomputable instance : Dec (standard (EN k)).Sub :=
  ⟨fun v => (standard (EN k)).read (dec v), fun S =>
    (congrArg _ (dec_enc ((standard (EN k)).written S))).trans (LatData.read_written ..)⟩

private noncomputable instance : ∀ x, Dec ((bothSig k).Answer x)
  | .inl I => inferInstanceAs (Dec (Fin I.D → ℤ))
  | .inr _ => inferInstanceAs (Dec (Matrix (Fin 2) (Fin 2) (EN k) ⊕ (standard (EN k)).Sub))

private theorem poly_line {Γ : Ctx} {k : Γ.ι → ℕ} {H : Γ.ι → List (List ℤ)} (hk : PolyU Γ fun i => 2 ^ k i)
    (hH : Poly Γ H) : Poly Γ fun i => (standard (EN (k i))).hold ((standard (EN (k i))).read (H i)) := by
  have lattice := Poly.standard hk
  exact .data_hold hk .const lattice (.data_read hk .const lattice hH)

private theorem polyDec_answers {Γ : Ctx} {k : Γ.ι → ℕ} :
    PolyDec (Γ.all fun i => (bothSig (k i)).Query) fun p => (bothSig (k p.1)).Answer p.2.1 := by
  let Δ := (Γ.all fun i => (bothSig (k i)).Query).ext (fun _ => BinaryTree) fun _ _ => True
  have asked : Poly Δ fun p => (p.1.2.1 : SamplingInstance ⊕ Query (EN (k p.1.1))) := Poly.var.weaken
  refine (Poly.sum_elim (Γ := Δ) (β := fun _ => BinaryTree) (f := fun p I => enc (dec p.2.1 : Fin I.D → ℤ))
    (g := fun p _ => enc (dec (α := Matrix (Fin 2) (Fin 2) (EN (k p.1.1)) ⊕ (standard (EN (k p.1.1))).Sub) p.2.1))
    asked ?sample ?plane).of_enc ?same
  case same => rintro ⟨⟨_, _ | _, _⟩, _⟩ <;> rfl
  case sample =>
    exact ((PolyDec.pi Poly.var.instance_b.enum_of_matrix .int).app Poly.var.weaken).of_enc fun _ => rfl
  case plane =>
    have degree :=
      (Poly.var (Γ := Δ) (α := fun p => Query (EN (k p.1.1))) (P := fun p q => p.1.2.1 = .inr q)).query_degree
    refine ((PolyDec.sum (.matrix .const .const (.en degree)) ?_).app Poly.var.weaken).of_enc fun _ => rfl
    exact poly_line degree.weaken (PolyDec.list (.list .int))

/-- The answers of both oracles for which the tree programs are made. -/
private def heard (cs ca : ℕ) (a₀ : ℚ) : AllowedAnswers (askSig (bothSig k).Query (bothSig k).Answer) :=
  fun x o => ∃ y ∈ o, (sampAns (2 * cs)).add (planeAns ca a₀) x y

private theorem sure_spoken :
    ∀ q, (spokenTwo q).Sure (AllowedAnswers.add ⊤ (heard cs ca a₀)) (twoAns (k := k) (2 * cs) ca a₀ q)
  | .inl (.inl _) | .inr _ => by
    rintro _ ⟨_, ⟨y, rfl, short⟩, rfl⟩
    exact short
  | .inl (.inr _) => fun _ _ => trivial

section
variable {α : Type} {t : Alg (Two (EN k)) α} {D : ℕ}

private theorem asked_spoken {x} (asked : (t.subst spokenTwo).Asked (AllowedAnswers.add ⊤ (heard cs ca a₀)) (.inr x)) :
    t.Asked (twoAns (2 * cs) ca a₀) (x.elim (fun I => .inl (.inl I)) .inr) := by
  refine Asks.subst_asked (ok' := Sum.elim ⊤ fun x => t.Asked (twoAns (2 * cs) ca a₀)
    (Sum.elim (fun I => .inl (.inl I)) .inr x)) (fun q _ => sure_spoken q) ?_ _ asked
  rintro ((I | n) | q) asked
  exacts [.bind (.ask asked) fun _ _ => .pure, .ask trivial, .bind (.ask asked) fun _ _ => .pure]

variable (valid : t.Asks ⊤ (Sum.elim (OnInstance D) ⊤))
include valid

private theorem allowed {L : Laws sampSig} {L' : Laws (planeSig (EN k))} {ca : ℕ → ℕ}
    (brief : ∀ I, L I ⊆ Laws.on (IsBrief cs) I)
    (plane : ∀ b q, ∀ μ ∈ L' q, ∀ y, μ y ≠ 0 → bitSize y ≤ b → planeAns (ca b) a₀ q y) :
    AllowedAsk (fun b => heard cs (ca b) a₀) (t.subst spokenTwo) (bothLaws L L') := by
  rintro b x asked _ ⟨μ, mem, rfl⟩ o possible short
  obtain ⟨y, drawn, rfl⟩ := (PMF.mem_support_map_iff ..).1 possible
  refine ⟨y, rfl, ?_⟩
  obtain I | q := x
  · have posed := valid.of_top _ (asked_spoken asked)
    exact sampAns_of_bitSize_le (brief I mem y drawn posed.1 posed.2.1)
  · exact plane b q μ mem y drawn (short y rfl)

private theorem events_spoken : (t.subst spokenTwo).events (Laws.fair.add (S' := askSig _ _)
    (bothLaws (gaussOn (IsBrief cs)) (.on (correct a₀)))) ≤ t.events (both cs ca k a₀).laws := by
  refine (wp_subst ..).trans_le (wp_mono_fn (ans := ⊤) (Laws.good_top _ _) le_rfl ?_)
  rintro ((I | n) | q) asked f
  · refine add_le_add_right (iSup₂_le ?_) _
    rintro _ ⟨μ, mem, rfl⟩
    have posed := valid _ asked
    exact (PMF.tsum_map_mul ..).trans_le (le_iSup₂_of_le μ
      ⟨mem.1, fun y drawn => sampAns_of_bitSize_le (mem.2 y drawn posed.1 posed.2.1)⟩ le_rfl)
  · rfl
  · refine add_le_add_right (iSup₂_le ?_) _
    rintro _ ⟨μ, mem, rfl⟩
    exact (PMF.tsum_map_mul ..).trans_le (le_iSup₂_of_le μ mem le_rfl)

private theorem asks_brief {ok} (calls : t.Asks (twoAns (2 * cs) ca a₀) ok) :
    t.Asks (((IsBrief cs).add ⊤).add (correct a₀)) ok := fun q asked => by
  refine calls q ((mono_of_asked ?_).2 q asked)
  rintro ((I | n) | q) asked y brief
  exacts [have posed := valid.of_top _ asked; sampAns_of_bitSize_le (brief posed.1 posed.2.1), trivial, .inl brief]

end

/-- The calls to both oracles as messages take polynomial time. -/
private theorem feas_spoken {Γ : Ctx} {k cs ca m : Γ.ι → ℕ} {a₀ : Γ.ι → ℚ} {P : ∀ i, (Two (EN (k i))).Query → Prop}
    (hm : PBd Γ m) (short : ∀ i q, P i q → ∀ a, twoAns (2 * cs i) (ca i) (a₀ i) q a → leafCount a ≤ m i) :
    Feas (Γ.query (fun i => Two (EN (k i))) P) (fun p => AllowedAnswers.add ⊤ (heard (cs p.1) (ca p.1) (a₀ p.1)))
      fun p => spokenTwo p.2.1 := by
  refine .query_add (S := fun _ => SamplingAndCoins) (S' := fun i => planeSig (EN (k i))) (h := fun _ => spokenTwo)
    (ans := fun i => AllowedAnswers.add ⊤ (heard (cs i) (ca i) (a₀ i)))
    (.query_add (S := fun _ => sampSig) (S' := fun _ => coinSig) (h := fun _ q => spokenTwo (.inl q))
      (ans := fun i => AllowedAnswers.add ⊤ (heard (cs i) (ca i) (a₀ i))) ?sample
      (.inl (t := fun p => .ask (S := coinSig) _)
        (.coin (@Poly.var _ _ (fun _ => ⟨InterfaceCode.q (S := coinSig)⟩) _))))
    ?plane
  case sample =>
    let Δ := Γ.ext (fun _ => SamplingInstance) fun i I => P i (.inl (.inl I))
    have posed : Poly Δ fun p => p.2.1 := .var
    have zero : Poly Δ fun p => (0 : Fin p.2.1.D → ℤ) := .lam posed.instance_b.enum_of_matrix (.const (0 : ℤ))
    refine .bind (.ask ((PolyT.const _).cons posed.inl) (.of_le ((PBd.const 2).add hm.weaken) ?_)) (.pure ?_)
    · rintro p _ ⟨y, rfl, brief⟩
      exact Nat.add_le_add_left (short _ _ p.2.2 y brief) 2
    · exact (Poly.var (Γ := Δ) (α := fun p => Option (Fin p.2.1.D → ℤ))).option_getD zero.weaken
  case plane =>
    let Δ := Γ.ext (fun i => Query (EN (k i))) fun i q => P i (.inr q)
    have posed : Poly Δ fun p => p.2.1 := .var
    refine .bind (.ask ((PolyT.const _).cons posed.inr) (.of_le ((PBd.const 2).add hm.weaken) ?_)) (.pure ?_)
    · rintro p _ ⟨y, rfl, brief⟩
      exact Nat.add_le_add_left (short _ _ p.2.2 y brief) 2
    · exact (Poly.var (Γ := Δ) (α := fun p => Option (Answer (EN (k p.1))))).option_getD (poly_zero posed).weaken

/-- An answer of at most `b` bits is short for the exponent `ca + b + 1`. -/
private theorem room_for {b : ℕ} {q : Query (EN k)} {y : Answer (EN k)} (brief : bitSize y ≤ b) :
    2 * leafCount y ≤ (2 * leafCount q) ^ (ca + b + 1) :=
  calc 2 * leafCount y ≤ b + 1 := (length_bitsOf y).ge.trans (Nat.succ_le_succ brief)
    _ ≤ 2 ^ (ca + b + 1) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right 2 (BinaryTree.size_pos _)) _

private theorem RunsTwo.mono {z z' : ℕ} {R x : BinaryTree} {β : Type} [Enc β] {t : Alg (Two (EN k)) β}
    (h : RunsTwo cs ca z a₀ R x t) (le : z ≤ z') : RunsTwo cs ca z' a₀ R x t :=
  ⟨h.size.trans le, h.runs.mono (mul_le_mul_right (Nat.cast_le.2 le) _) le le le,
    h.answers.mono fun _ short a ha => (short a ha).trans le⟩

/-! ## One program -/

section
variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {k : ι → ℕ} (a₀ : ι → ℚ)
  (x : ∀ i, α i) (t : ∀ i, Alg (Two (EN (k i))) (β i)) (R : BinaryTree)

/-- An input, a constant `c_s`, and for answers of at most `b` bits an exponent and a bound within which `R` runs. -/
private structure Talk : Type where
  i : ι
  cs : ℕ
  (ca z : ℕ → ℕ)
  within : ∀ b, RunsTwo cs (ca b) (z b) (a₀ i) R (enc (x i)) (t i)

variable {a₀ x t} {u D : ι → ℕ}

/-- ONE program executes the program `R` with both oracles, whatever `c_s` is and however long the answers are. -/
theorem exists_consults (two : ∀ i, 2 ≤ u i) (near : ∀ i, IsA0 (k i) (a₀ i))
    (valid : ∀ i, (t i).Asks ⊤ (Sum.elim (OnInstance (D i)) ⊤)) (spaced : ∀ i, ∃ cnt r, Spaced ⊤ cnt r (t i)) :
    ∃ᵈ (F : Tape.Source) (d : ℕ), ∀ cs ca A C, ShortAnswers ca → AllRunTwo a₀ u x t R cs ca A →
      (∀ ca' ≥ ca, ∃ A', AllRunTwo a₀ u x t R cs ca' A') → constFor d (cs + ca) 0 A ≤ C →
      ∀ i b good, bitSize (x i) ≤ b → (t i).Sure ⊤ good →
        Consults F.oracle cs (a₀ i) (x i) (t i) good (D i) ((u i * b) ^ C) ((u i * b) ^ C) ((u i * b) ^ C) := by
  let size (c : Talk a₀ x t R) (b : ℕ) := (2 * c.z b + 2) ^ (2 * (c.cs + c.ca b) + 1)
  let Γ := untoldCtx (fun p : Talk a₀ x t R × ℕ => size p.1 p.2 + p.2) fun p => x p.1.i
  have bound : PBd Γ fun p => p.1.z p.2 := pbd_untold.of_le fun p =>
    le_add_right (le_trans (by omega) (Nat.le_self_pow (Nat.succ_ne_zero _) (2 * p.1.z p.2 + 2)))
  have run (p : Γ.ι) := p.1.within p.2
  have given : Feas Γ (fun p => twoAns (2 * p.1.cs) (p.1.ca p.2) (a₀ p.1.i)) fun p => t p.1.i :=
    .intro bound bound bound (fun p => (run p).runs.space) (.of_le bound fun p => (run p).runs.out) bound
      (fun p => (run p).runs.asks) (.of_le bound fun p =>
        have ⟨_, _, rounds⟩ := spaced p.1.i
        SimY.notes (run p).runs.space rounds.of_top)
  obtain ⟨s, closes⟩ := exists_gambler (u := size) (x := fun c => x c.i) (t := fun c => (t c.i).subst spokenTwo)
    (ans := fun c b => heard c.cs (c.ca b) (a₀ c.i))
    (given.subst (feas_spoken (Γ := Γ) bound fun p => (run p).answers) (fun _ q _ => sure_spoken q)
      (by rintro _ ((_ | _) | _) <;> trivial)) polyDec_answers
  refine ⟨s.1, s.2, fun cs ca A C short runs longer hC i b good input sure => ?_⟩
  choose A' runs' using fun n => longer (ca + n + 1) (by omega)
  obtain ⟨executes, begun, -⟩ := closes ⟨i, cs, (ca + · + 1), _, (runs' · i)⟩ _
    (allowed (L' := .on ⊤) (valid i) (fun _ => le_rfl) fun n q _ _ y _ brief => .inr (room_for brief))
  set M := u i * b
  have size_le : leafCount (x i) ≤ b := (leafCount_le_length_bitsOf _).trans input
  have base : 2 ≤ M := (two i).trans (Nat.le_mul_of_pos_right _ ((BinaryTree.size_pos _).trans_le size_le))
  have within := (runs i).mono (Nat.pow_le_pow_left (Nat.mul_le_mul_left (u i) size_le) A)
  obtain ⟨lengths, time⟩ := le_pow_constFor base hC
  have written {γ : Type} [Enc γ] {y : γ} (le : leafCount y ≤ M ^ A) : bitSize y ≤ 2 * M ^ A :=
    ((Nat.le_succ _).trans_eq (length_bitsOf y)).trans (by omega)
  refine ⟨s.1.classical_oracleWith _, executes, begun, sure, valid i, (asks_brief (valid i) within.runs.asks).mono ?_,
    fun q => (2 * leafCount q) ^ ca, fun q y correct => ?_, ?_⟩
  · rintro ((I | _) | q) le
    exacts [(written ((Nat.le_add_left ..).trans ((Nat.le_add_left ..).trans le))).trans lengths, trivial,
      (written ((Nat.le_add_left ..).trans le)).trans lengths]
  · exact ((Nat.le_succ _).trans_eq (length_bitsOf y)).trans (short _ _ (near i) q y (.inl correct))
  have answers y (asked : ((t i).subst spokenTwo).Asked (AllowedAnswers.add ⊤ (heard cs ca (a₀ i))) (.inr y)) :
      Sum.elim (bitSize · ^ cs) (fun q => (2 * leafCount q) ^ ca) y ≤ (2 * M ^ A) ^ (cs + ca) := by
    have pos : 0 < 2 * M ^ A := by positivity
    obtain I | q := y <;> have le := within.runs.asks _ (asked_spoken asked)
    · exact (Nat.pow_le_pow_left (written ((Nat.le_add_left ..).trans ((Nat.le_add_left ..).trans le))) cs).trans
        (Nat.pow_le_pow_right pos (Nat.le_add_right ..))
    · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 ((Nat.le_add_left ..).trans le)) ca).trans
        (Nat.pow_le_pow_right pos (Nat.le_add_left ..))
  have gambles {L : Laws sampSig} (brief : ∀ I, L I ⊆ Laws.on (IsBrief cs) I) :=
    (closes ⟨i, cs, fun _ => ca, _, fun _ => within⟩ _ (allowed (L' := .on (correct (a₀ i))) (valid i) brief
      fun _ _ _ mem y drawn _ => .inl (mem y drawn))).2.2 _ _ answers
  replace time := time _ (((Nat.le_succ _).trans_eq (length_bitsOf _)).trans (Nat.mul_le_mul_left 2 within.size))
  refine ⟨fun K speaks kept => ?_, fun O n r hr kept => ((gambles fun _ => le_rfl).housed n 0 O r hr kept).trans
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans time)⟩
  have vegas := (gambles fun _ _ mem => mem.2).vegas _ (by finiteness)
    ((events_spoken (valid i)).trans within.runs.solves.events) K speaks kept
  refine ⟨vegas.terminates, fun T => (vegas.steps T).trans ?_⟩
  rw [one_mul]
  exact_mod_cast time

end

section
variable {α β : Type} [Enc α] [Enc β] {F} {x : α} {t : Alg (Two (EN k)) β} {good : β → Prop} {D B B' T : ℕ}

/-- The bounds may be increased; that for the inputs of the rank-two oracle may be replaced by another one. -/
theorem Consults.mono (h : Consults F cs a₀ x t good D B B' T) {D₁ B₁ B₁' T₁ : ℕ} (hD : D ≤ D₁) (hB : B ≤ B₁)
    (planes : t.Asks (((IsBrief cs).add ⊤).add (correct a₀)) (Sum.elim ⊤ (bitSize · ≤ B₁'))) (hT : T ≤ T₁) :
    Consults F cs a₀ x t good D₁ B₁ B₁' T₁ :=
  { h with
    instances := h.instances.mono fun
      | .inl q => OnInstance.mono hD q
      | .inr _ => id
    lengths := (h.lengths.and planes).mono fun
      | .inl (.inl _) => fun short => le_trans short.1 hB
      | .inl (.inr _) => fun _ => trivial
      | .inr _ => And.right
    steps := h.steps.imp fun _ steps => ⟨steps.1, fun K speaks kept => (steps.2.1 K speaks kept).mono (mod_cast hT),
      fun O n r hr kept => (steps.2.2 O n r hr kept).trans hB⟩ }

theorem Consults.of_le {B₁ : ℕ} (h : Consults F cs a₀ x t good D B B B) (le : B ≤ B₁) :
    Consults F cs a₀ x t good D B₁ B₁ B₁ :=
  h.mono le_rfl le (h.lengths.mono fun
    | .inl _ => fun _ => trivial
    | .inr _ => fun short => le_trans short le) le

end

theorem ShortAnswers.mono {ca' : ℕ} (h : ShortAnswers ca) (le : ca ≤ ca') : ShortAnswers ca' :=
  fun k a₀ near q y answer => (h k a₀ near q y answer).trans
    (Nat.pow_le_pow_right (Nat.mul_pos two_pos (BinaryTree.size_pos _)) le)

open Approx in
/-- Proposition D.4 on the trusted machine: ONE program executes `R`, the program of its part (c). -/
theorem exists_stepsOutside (R : BinaryTree) : ∃ᵈ (F : Tape.Source) (d : ℕ × ℕ), ∀ cs ca A, ShortAnswers ca →
    ApproxRuns R cs ca A → (∀ ca' ≥ ca, ∃ A', ApproxRuns R cs ca' A') →
      let C := (d.2 + 6) * constFor d.1 (cs + ca) 0 A
      ShortValues cs C ∧ StepsOutside F.oracle cs Const.CR C := by
  have spaced (x : Input) : ∃ cnt r, Spaced ⊤ cnt r (approx x.U x.η) :=
    have ⟨_, _, rounds⟩ := approx_spaced (Γ := .of Unit) (U := fun _ => x.U) (η := fun _ => x.η) (.un_const _)
      (.un_const _) (.const _) (.const _) (fun _ => x.ok) (.const _)
    ⟨_, _, rounds ()⟩
  obtain ⟨F, d, consults⟩ := exists_consults (x := fun x : Input => (x.U, x.η)) R two_le_room (fun _ => isA0_a0 _)
    (fun x => (approx_asks x.U x.ok).mono fun
      | .inl _ => id
      | .inr _ => fun _ => trivial) spaced
  obtain ⟨c, written⟩ := BitsGe.le (α := fun p : ℕ × ℕ => LatData (EN p.1) (Fin p.2) × ℚ)
  refine ⟨F, (d, c), fun cs ca A short runs longer => ⟨runs.2 _ ?_, fun k δ U η β h₁ h₂ h₃ hβ => ?_⟩⟩
  · refine le_trans ?_ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    unfold constFor
    nlinarith [Nat.zero_le (A * (cs + ca)), Nat.zero_le ((A + 2) * (2 * (cs + ca) + 2) * d)]
  let x : Input := ⟨k, δ, U, η, Nat.one_le_two_pow, h₁, h₂, h₃⟩
  have two : 2 ≤ β := x.two_le_bits.trans hβ
  have base : β ≤ x.room * β := Nat.le_mul_of_pos_left _ (two_pos.trans_le (two_le_room x))
  have size : leafCount (U, η) ≤ (x.room * β) ^ (c + 4) :=
    ((written (k, δ) _).trans (by gcongr)).trans (mul_sq_le two base)
  have string : bitSize (U, η) ≤ (x.room * β) ^ (c + 5) := ((Nat.le_succ _).trans_eq (length_bitsOf _)).trans
    ((Nat.mul_le_mul (two.trans base) size).trans_eq (pow_succ' ..).symm)
  have power (C : ℕ) : (x.room * (x.room * β) ^ (c + 5)) ^ C ≤ (x.room * β) ^ ((c + 6) * C) :=
    (Nat.pow_le_pow_left ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))).trans_eq
      (pow_succ' ..).symm) C).trans_eq (pow_mul ..).symm
  exact (consults cs ca A _ short runs.1 (fun ca' le => (longer ca' le).imp fun _ => And.left) le_rfl x _ _ string
    ((approx_spec x.ok U).mono fun _ => And.left)).of_le (power _)

/-- Step 1 (i) to (iii) of the proof of Lemma 23.6 on the trusted machine: ONE program executes `R`. -/
theorem exists_planeStep (R : BinaryTree) : ∃ᵈ (F : Tape.Source) (d : ℕ × ℕ), ∀ cs ca A, ShortAnswers ca →
    StepRuns R cs ca A → (∀ ca' ≥ ca, ∃ A', StepRuns R cs ca' A') →
      PlaneStep F.oracle cs (constFor d.1 (cs + ca) 0 A + d.2) := by
  obtain ⟨_, _, spaced⟩ := exists_step_spaced
  obtain ⟨F, d, consults⟩ := exists_consults (x := fun p : Σ k, Query (EN (k + 1)) => p.2)
    (u := fun p => 2 * 2 ^ (p.1 + 1)) R (fun _ => Nat.le_mul_of_pos_right 2 (Nat.two_pow_pos _)) (fun _ => isA0_a0 _)
    (fun p => (step_asks p.2).mono fun
      | .inl _ => id
      | .inr _ => fun _ => trivial) fun p => have ⟨_, _, rounds⟩ := spaced p.1 p.2; ⟨_, _, rounds⟩
  obtain ⟨c, length⟩ := exists_length_le
  refine ⟨F, (d, Const.CPlane + Const.CBits * c), fun cs ca A short runs longer k q β hβ => ?_⟩
  intro M
  have up {i} (h : i ≤ Const.CPlane + Const.CBits * c) :
      (2 * 2 ^ k) ^ i ≤ M ^ (constFor d (cs + ca) 0 A + (Const.CPlane + Const.CBits * c)) :=
    (Nat.pow_le_pow_left (by simp only [M]; omega) i).trans (Nat.pow_le_pow_right (by positivity) (le_add_left h))
  refine (consults cs ca A _ short runs longer (Nat.le_add_right ..) ⟨k, q⟩ β _ hβ
    (step_sure q (near_a0 Nat.one_le_two_pow).le)).mono
    ((mDim_plane_le Nat.one_le_two_pow).trans (up (Nat.le_add_right ..))) le_rfl ((step_asks q).of_top.mono ?_) le_rfl
  rintro (q' | q') h
  exacts [trivial, (length k q').trans ((Nat.pow_le_pow_left h.1 c).trans
    ((pow_mul ..).ge.trans (up (Nat.le_add_left ..))))]

theorem bothExist : BothExist := by
  intro cs hcs k a₀ near u room L
  let L' := bothLaws (gaussOn fun I y => bitSize y ≤ bitSize I ^ cs) (.on (correct (E := EN k) a₀))
  have total : L'.Total := ⟨fun
    | .inl I => (nonempty_gaussOn hcs I).image _
    | .inr q => (nonempty_gaussTwo near (.inr q)).image _⟩
  have le : ∀ x, L' x ⊆ L x
    | .inl _ => Set.image_mono fun _ mem => ⟨mem.1, fun y possible _ _ => mem.2 y possible⟩
    | .inr _ => le_rfl
  obtain ⟨K, speaks, kept⟩ := Letter.exists_speaks L'
  refine ⟨K, speaks.mono le, fun t possible => (kept _ ?_ t possible).mono le⟩
  rintro x _ ⟨μ, mem, rfl⟩ y possible
  obtain ⟨_, drawn, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 possible
  obtain I | q := x
  exacts [mem.2 y drawn, room q y (mem y drawn)]

end QL.Part3
