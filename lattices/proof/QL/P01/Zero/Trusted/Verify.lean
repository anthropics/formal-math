/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Short.FP
public import QL.P01.Zero.Trusted.Self
public import QL.P01.Zero.Answers.Queries
public import QL.Close.Long.Basic
import QL.Close.Long.Hosted

/-! # Corollary 9.11 in the trusted words: the quantum program and the verifier -/

public section

namespace QL

open Alg Machine

variable {stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))}

/-- Whether a string spells a record is a question of syntax. -/
private theorem Reads.record {Γ : Ctx} : Reads Γ fun _ => List Answered :=
  (filtQuery.sigma ((of_dec (.intSub Poly.var.un_filtQuery_r)).list.prod bits)).list

open Classical in
/-- ONE classical program executes the test `t` and so decides `P`. -/
theorem Feas.exists_judge {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i} {t : ι → Alg noInterface Bool}
    {P : ι → Prop} (h : Brisk (.given x) (fun _ => ⊤) t) (sure : ∀ i, (t i).Sure ⊤ (· = decide (P i))) :
    ∃ᵈ (s : Source) (C₀ : ℕ), ∀ C, C₀ ≤ C → Judges s.plain C x P ∧ ∀ i, MapsBy s.plain C (x i) (t i) := by
  obtain ⟨s, C₀, H⟩ := h.exists_fp sure
  refine ⟨s, C₀, fun C hC => ⟨⟨(H C hC).1.1, fun i hp => ?_, fun i hp => ?_⟩, (H C hC).2⟩⟩
  · simpa only [decide_eq_true hp] using (H C hC).1.2 i
  · simpa only [decide_eq_false hp] using (H C hC).1.2 i

section Roomy

variable {ι : Type} {A : ι → Type} [∀ i, Enc (A i)] {ρ : ι → ℕ} {x : ∀ i, A i}

/-- The object `x i` is given; time is polynomial in its size and in `ρ i`. -/
@[expose, reducible] def roomy (ρ : ι → ℕ) (x : ∀ i, A i) : Ctx :=
  .two ι (fun i => enc (x i)) ρ fun i => leafCount (x i)

theorem poly_roomy : Poly (roomy ρ x) x := ⟨.inp, .two_of_two⟩

theorem pbd_roomy : PBd (roomy ρ x) ρ := .one_of_two

theorem roomy_le {ρ' : ι → ℕ} (h : PBd (roomy ρ' x) ρ) : (roomy ρ' x).Le (roomy ρ x) fun i => i :=
  .of_two .inp h poly_roomy.leafCount

end Roomy

/-- A quantum program that is told the length of its input, a classical verifier, and the constant of their time. -/
structure CheckedProg : Type where
  source : Long.Source
  checker : Source
  C : ℕ

/-- The quantum program. -/
@[expose] def CheckedProg.prog (x : CheckedProg) : Crypto.Prog Empty Empty := x.source.prog

/-- The classical program. -/
@[expose] def CheckedProg.verifier (x : CheckedProg) : Crypto.Prog Empty Empty := x.checker.plain

/-- As `CheckedProg`, with a verifier that is not told how long it may run. -/
structure ReportingProg : Type where
  source : Long.Source
  checker : Tape.Source
  C : ℕ

@[expose, inherit_doc CheckedProg.prog] def ReportingProg.prog (x : ReportingProg) : Crypto.Prog Empty Empty :=
  x.source.prog

@[expose, inherit_doc CheckedProg.verifier] def ReportingProg.verifier (x : ReportingProg) : Crypto.Prog Empty Empty :=
  x.checker.det

/-- A family of algorithms with a filtration oracle, with their inputs. -/
structure FiltProblem {ι : Type} (In Out : ι → Type) : Type 1 where
  /-- a bound for the ring degrees of the queries -/
  n : ι → ℕ
  /-- a bound for the ranks of the queries -/
  k : ι → ℕ
  /-- a bound for the number of queries -/
  queries : ι → ℕ
  /-- time is polynomial in the input and in this number -/
  ρ : ι → ℕ
  data : ∀ i, In i
  text : ∀ i, Alg filtSig (Out i)
  /-- the code of the parameters on which the size of the machine depends -/
  key : ι → BinaryTree

namespace FiltProblem

variable {ι : Type} {In Out : ι → Type} [∀ i, Enc (In i)] [∀ i, Enc (Out i)]

section Texts

variable (p : FiltProblem In Out) (i : ι)

/-- The queries of the algorithm with the oracle. -/
abbrev Asking : Prop := QL.Asking (p.text i) (p.queries i)

/-- The quantum algorithm of Corollary 9.11. -/
noncomputable abbrev reported (stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))) :
    Alg runSig (Option (Out i × List Bool)) := QL.reported stop (p.queries i) (p.text i)

/-- The string spells the record `l` of few answers with certificates. -/
@[expose] def Spelled (s : List Bool) (l : List Answered) : Prop := enc l = BinaryTree.parse s ∧ l.length ≤ p.queries i

/-- The verification accepts with the record that the string spells. -/
@[expose] def Verified (o : Out i × List Bool) : Prop := ∃ l, p.Spelled i o.2 l ∧ Checked (p.text i) (o.1, l)

open Classical in
/-- The string is read; then the verification of Corollary 9.11 (b). -/
@[expose] noncomputable def verifier (o : Out i × List Bool) : Alg noInterface Bool :=
  if h : ∃ l, p.Spelled i o.2 l then check guarded (p.text i) (o.1, h.choose) else .pure false

end Texts

variable {p : FiltProblem In Out}

section
omit [∀ i, Enc (In i)] [∀ i, Enc (Out i)]

theorem Verified.out {i : ι} {o : Out i × List Bool} (ho : p.Verified i o) : (p.text i).Out filtAns o.1 :=
  have ⟨_, _, checked⟩ := ho
  checked.out

theorem spelled_bitsOf {i : ι} {l : List Answered} (few : l.length ≤ p.queries i) : p.Spelled i (bitsOf l) l :=
  ⟨(List.append_nil _ ▸ BinaryTree.parse_prefixCode_append _ [] :).symm, few⟩

private theorem Spelled.verifier_eq {i : ι} {o : Out i × List Bool} {l} (h : p.Spelled i o.2 l) :
    p.verifier i o = check guarded (p.text i) (o.1, l) := by
  have spelled : ∃ l, p.Spelled i o.2 l := ⟨l, h⟩
  rw [verifier, dite_eq_left spelled, Enc.Injective.inj (spelled.choose_spec.1.trans h.1.symm)]

open Classical in
private theorem sure_verifier (i : ι) (o : Out i × List Bool) :
    (p.verifier i o).Sure ⊤ (· = decide (p.Verified i o)) := by
  intro b out
  refine Bool.eq_iff_iff.2 (.trans ⟨?_, fun ⟨l, spelled, checked⟩ => ?_⟩ decide_eq_true_iff.symm)
  · rintro rfl
    by_cases h : ∃ l, p.Spelled i o.2 l
    · exact h.imp fun l spelled => ⟨spelled, (spelled.verifier_eq ▸ out : (check guarded _ _).Out ⊤ true)⟩
    · rw [verifier, dite_eq_right h] at out
      cases out
  · exact (spelled.verifier_eq ▸ out).unique checked

theorem Asking.verified_reported {i : ι} (h : p.Asking i) (hs : Certifies stop) : (p.reported i stop).Sure runLaws.ans
    fun o => ∀ y, o = some y → p.Verified i y := by
  rintro _ ⟨_ | y, out, rfl⟩ _ ⟨⟩
  exact ⟨y.2, spelled_bitsOf (h.length_queried hs.answers _ out y rfl), h.checked_queried hs.answers _ out y rfl⟩

theorem Asking.prob_reported {i : ι} (h : p.Asking i) (hs : Certifies stop) :
    (p.reported i stop).prob runLaws (· = none) ≤ 1 / 2 :=
  (prob_bind_pure _).le.trans ((prob_mono (by simp)).trans (h.prob_queried hs.answers))

end

/-- The algorithms take time polynomial in the input and `ρ`, and the bounds can be computed from the input. -/
structure Feasible (p : FiltProblem In Out) : Prop where
  oracular : Oracular (roomy p.ρ p.data) p.n p.k p.queries p.text
  n_pos : ∀ i, 1 ≤ p.n i
  two_le : ∀ i, 2 ≤ p.k i
  room_pos : ∀ i, 1 ≤ p.ρ i
  room_le : ∀ i, p.ρ i ≤ 2 ^ (2 * p.k i) ^ 2
  room_le_rpow : ∀ i, p.ρ i ≤ (2 : ℝ) ^ (Real.log (ModuleLattices.samplingRank 2 (p.n i) (p.k i)) ^ 2)
  degree : Poly (.given p.data) p.n
  rank : ∃ k', Poly (.given p.data) k' ∧ (∀ i, p.k i ≤ k' i ∧ k' i ≤ 11 * p.k i) ∧
    Indifferent (Function.onFun Eq p.key) fun i => (p.n i, k' i)

/-- The quantum algorithm takes time polynomial in its input and in `2^((k² lg 2n + k⁴)²)`. -/
structure Reports (stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))) (p : FiltProblem In Out) : Prop where
  asking : ∀ i, p.Asking i
  prompt : Long.Prompt (budgeted p.n p.k fun i => enc (p.data i)) fun i => p.reported i stop

namespace Feasible

variable (h : p.Feasible)
include h

private theorem k_pos (i) : 1 ≤ p.k i := one_le_two.trans (h.two_le i)

theorem reports [∀ i, Enc.Injective (Out i)] (hs : Certifies stop) : p.Reports stop := by
  have room_le i : p.ρ i ≤ budget (p.n i) (p.k i) ^ 5 := Nat.cast_le (α := ℝ).1 <| (h.room_le_rpow i).trans <| by
    simpa using le_budget_pow (C := 2) (C' := 1) (c := 5) (k := p.k i) (h.n_pos i) zero_le_one (by norm_num)
  have up : (budgeted p.n p.k fun i => enc (p.data i)).Le (roomy p.ρ p.data) fun i => i :=
    roomy_le (ρ' := fun i => budget (p.n i) (p.k i)) ((pbd_roomy.pow 5).of_le room_le)
  have prompt := (h.oracular.le up).prompt_queried hs
    (.of_budget (pbd_budgeted.of_le fun i => by rw [max_eq_left (h.two_le i)]))
  exact ⟨h.oracular.asking, prompt.map (by poly)⟩

/-- The verification is polynomial in its own input and in `ρ`. -/
private theorem brisk_verifier [∀ i, Enc.Injective (Out i)] :
    Brisk ((roomy p.ρ p.data).all fun i => Out i × List Bool) (fun _ => ⊤) fun x => p.verifier x.1 x.2.1 := by
  classical
  let Γ := (roomy p.ρ p.data).all fun i => Out i × List Bool
  have string : Poly Γ fun x => BinaryTree.parse x.2.1.2 := Poly.var.snd.val_parse
  have readable : Poly Γ fun x => ∃ l, p.Spelled x.1 x.2.1.2 l :=
    (string.spells_and (Q := fun (x : Γ.ι) (l : List Answered) => l.length ≤ p.queries x.1)
      (Reads.record.spells .refl string) (by poly)).congr_iff
      fun _ => by simp [Spelled, Spells]
  have record : Poly (Γ.sub fun x => ∃ l, p.Spelled x.1 x.2.1.2 l) fun x => x.2.choose :=
    string.weakenSub.of_enc fun x => x.2.choose_spec.1.symm
  have output : Poly Γ fun x => x.2.1.1 := Poly.var.fst
  exact .dite readable (h.oracular.brisk_check.le (Ctx.Le.refl.ext.sub.cut (output.weakenSub.mk record)
    fun _ => trivial)) (.pure (.const false))

private theorem two_pow_le (i) : 2 ^ p.k i ^ 2 ≤ (2 * p.k i * p.n i) ^ p.k i ^ 2 :=
  Nat.pow_le_pow_left (by nlinarith [h.n_pos i, h.k_pos i]) _

/-- The length of the string. -/
private theorem exists_short (hs : Certifies stop) :
    ∃ᵈ D : ℕ, ∀ i, (p.reported i stop).Sure runLaws.ans fun o => ∀ y, o = some y →
      y.2.length ≤ ((2 * p.k i * p.n i) ^ p.k i ^ 2 * max (leafCount (p.data i)) 64) ^ D := by
  have asking := h.oracular.asking
  let _ : Enc filtSig.Query := ⟨InterfaceCode.q⟩
  let Γ := roomy (fun i => (2 * p.k i * p.n i) ^ p.k i ^ 2) p.data
  have room_le i : p.ρ i ≤ ((2 * p.k i * p.n i) ^ p.k i ^ 2) ^ 4 :=
    calc p.ρ i ≤ 2 ^ (2 * p.k i) ^ 2 := h.room_le i
      _ = (2 ^ p.k i ^ 2) ^ 4 := by
        rw [← pow_mul]
        congr 1
        ring
      _ ≤ _ := Nat.pow_le_pow_left (h.two_pow_le i) 4
  have room : PBd Γ p.ρ := (pbd_roomy.pow 4).of_le room_le
  have up : Γ.Le (roomy p.ρ p.data) fun i => i := roomy_le room
  have asks : Small Γ (fun _ => FiltQuery) fun i q => (p.text i).Asked filtAns q := (h.oracular.brisk.feas.le up).asks
  let Δ := Γ.ext (fun _ => FiltQuery) fun i q => (p.text i).Asked filtAns q
  have within (x : Δ.ι) := h.oracular.within _ _ x.2.2
  have query : Poly Δ fun x => x.2.1 := .var
  have query_le (x : Δ.ι) : (2 * x.2.1.k * x.2.1.n) ^ x.2.1.k ^ 2 ≤ (2 * p.k x.1 * p.n x.1) ^ p.k x.1 ^ 2 := by
    obtain ⟨-, -, n_le, k_le⟩ := within x
    have base_pos : 0 < 2 * p.k x.1 * p.n x.1 := Nat.mul_pos (Nat.mul_pos two_pos (h.k_pos _)) (h.n_pos _)
    exact (Nat.pow_le_pow_left (by gcongr) _).trans (Nat.pow_le_pow_right base_pos (by gcongr))
  have entry := asks.sigma (τ := fun _ q => q.Chain × q.Cert)
    (Q := fun _ q r => r.1 = filtrationOf q.q.G ∧ ∃ Y, (stop q).Out runLaws.ans (some (Y, r.2)))
    ((Small.filtrationOf (by poly) fun x => (within x).1.posDef).prod
      (hs.short Δ _ (fun x => ⟨(within x).1, (within x).2.1⟩) query (pbd_roomy.weaken.of_le query_le)))
  obtain ⟨m, hm, small⟩ := entry.list (h.oracular.queries.bd.le up)
  have words : (Ctx.two ι Γ.inp (fun i => (2 * p.k i * p.n i) ^ p.k i ^ 2) fun i => max (leafCount (p.data i)) 64).Le Γ
      fun i => i := .of_two .inp .one_of_two (PBd.two_of_two.of_le fun _ => le_max_left ..)
  obtain ⟨D, hD⟩ := (((PBd.const 2).mul hm).le words).exists_mul_pow (s := 7) (by decide)
    fun i => le_trans (by decide) (Nat.mul_le_mul
      ((Nat.le_self_pow (pow_pos (h.k_pos i) 2).ne' 2).trans (h.two_pow_le i)) (le_max_right _ 64))
  refine ⟨D, fun i => ?_⟩
  rintro _ ⟨_ | y, out, rfl⟩ _ ⟨⟩
  have record_le := small i y.2 ⟨(asking i).length_queried hs.answers _ out y rfl, fun e he =>
    have ⟨asked, answered⟩ := (asking i).mem_queried hs.answers _ out y rfl e he
    have ⟨valid, pos⟩ := (asking i).valid _ asked
    ⟨asked, (hs.sure _ valid pos _ answered _ rfl).1, _, answered⟩⟩
  have length := (enc y.2).length_prefixCode
  refine le_trans ?_ (hD i)
  simp [leafCount] at *
  omega

end Feasible

variable (p stop) in
open Classical in
/-- `V` executes the verification of Corollary 9.11 (b), and the strings that are returned are short. -/
structure Verifies (V : Crypto.Prog Empty Empty) (C : ℕ) : Prop where
  rules : ∀ i o, Rules V C (p.ρ i) (p.data i, o) (decide (p.Verified i o))
  checks : ∀ i y l, l.length ≤ p.queries i → (∀ e ∈ l, e.1.Valid ∧ 1 ≤ e.1.k) →
    RunsText V (p.data i, y, bitsOf l) (check verifying (p.text i) (y, l))
  short : ∀ i κ, leafCount (p.data i) ≤ 64 * κ → (p.reported i stop).Sure runLaws.ans
    fun o => ∀ y, o = some y → y.2.length ≤ ModuleLattices.certBits C (p.n i) (p.k i) κ

variable (p stop) in
/-- The programs of Corollary 9.11 for the problem `p`: the quantum one carries out the algorithm with the oracle and
answers its queries by `stop`; the classical one carries out the verification. -/
structure SolvedBy (x : ReportingProg) : Prop where
  asking : ∀ i, p.Asking i
  carries : Long.RunsAll p.n p.k p.data (p.reported · stop) p.key x.source x.C
  verifies : p.Verifies stop x.verifier x.C

section Existence

variable [∀ i, Enc.Injective (Out i)] (h : p.Feasible) (hs : Certifies stop)
include h hs

private theorem Feasible.exists_verifies :
    ∃ᵈ (V : Tape.Source) (C₀ : ℕ), ∀ C, C₀ ≤ C → p.Verifies stop V.det C := by
  let Γ := Common.untoldCtx (fun x : Σ i, Out i × List Bool => p.ρ x.1) fun x => (p.data x.1, x.2)
  have given : Poly Γ fun x => (p.data x.1, x.2) := Common.poly_untold
  have input : Γ.Le (roomy p.ρ p.data) (·.1) := .of_two given.fst.1 Common.pbd_untold given.fst.2
  obtain ⟨V, C₀, runs⟩ := Common.exists_untoldTime (h.brisk_verifier.le (input.cut given.snd fun _ => trivial))
  obtain ⟨D, short⟩ := h.exists_short hs
  refine ⟨V, max C₀ D, fun C hC => ⟨fun i o => ?_,
    fun i y l few proper => ((spelled_bitsOf few).verifier_eq (o := (y, _)) ▸ (runs ⟨i, y, _⟩).1).imp fun _ run =>
      Executes.mono run fun _ b _ seen said => ⟨b, Behavior.to_loose (shown_check proper seen), said⟩,
    fun i κ hκ => (short i).mono fun o length y hy => (length y hy).trans ?_⟩⟩
  · have longer := Nat.cast_le (α := ℝ).2 (Nat.pow_le_pow_right (n := p.ρ i * (bitSize (p.data i, o) + 2))
      (Nat.mul_pos (h.room_pos i) (Nat.succ_pos _)) (le_of_max_le_left hC))
    exact ((runs ⟨i, o⟩).2 _ (h.room_pos i) (sure_verifier i o)).mono longer longer fun _ => id
  have two_le := (Nat.le_self_pow (pow_pos (h.k_pos i) 2).ne' 2).trans (h.two_pow_le i)
  have words_le : 64 ≤ 64 * κ := by
    have := (enc (p.data i)).size_pos
    unfold leafCount at hκ
    omega
  rw [ModuleLattices.certBits, mul_comm C, pow_mul, ← mul_pow]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (max_le hκ words_le)) D).trans
    (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) (le_of_max_le_right hC))

/-- The programs of Corollary 9.11; the quantum program is told `κ` only. -/
theorem Feasible.exists_solver : ∃ᵈ x : ReportingProg, p.SolvedBy stop x := by
  obtain ⟨asking, prompt⟩ := h.reports hs
  obtain ⟨V, C₀, verifies⟩ := h.exists_verifies hs
  obtain ⟨k', rank, between, blind⟩ := h.rank
  obtain ⟨P, C₁, carries⟩ := prompt.carries h.n_pos h.k_pos 11 h.degree rank (fun i => (between i).1)
    (fun i => (between i).2) blind
  exact ⟨⟨P, V, max C₀ C₁⟩, asking, carries _ (le_max_right ..), verifies _ (le_max_left ..)⟩

end Existence

namespace SolvedBy

variable {x : ReportingProg} (h : p.SolvedBy stop x)
include h

variable (hs : Certifies stop) {i : ι} {κ : ℕ} {good : Out i → Prop} (hκ : 1 ≤ κ) (sure : (p.text i).Sure filtAns good)
include hs hκ sure

theorem solves : SolvesWithin x.prog κ (p.data i) (ModuleLattices.steps x.C (p.n i) (p.k i) κ)
    fun o : Out i × List Bool => good o.1 :=
  h.carries.solvesWithin hκ ⟨fun _ out y e => sure _ ((h.asking i).verified_reported hs _ out y e).out,
    (h.asking i).prob_reported hs⟩

/-- The string that is returned is the record of queries, answers and certificates. -/
theorem solvesRecording : SolvesWithin x.prog κ (p.data i) (ModuleLattices.steps x.C (p.n i) (p.k i) κ)
    fun o : Out i × List Bool => (good o.1 ∧ o.2.length ≤ ModuleLattices.certBits x.C (p.n i) (p.k i) κ ∧
      Rules x.verifier x.C (p.ρ i) (p.data i, o) true) ∧
        ∃ l : List Answered, o.2 = bitsOf l ∧ l.length ≤ p.queries i ∧ Checked (p.text i) (o.1, l) := by
  classical
  refine fun input given => h.carries.solvesWithin hκ ⟨fun _ out y e => ?_, (h.asking i).prob_reported hs⟩ input given
  have verified := (h.asking i).verified_reported hs _ out y e
  have fits : leafCount (p.data i) ≤ 64 * κ :=
    (leafCount_le_length_bitsOf _).trans (given.2.length_le.trans_eq List.length_ofFn)
  refine ⟨⟨sure _ verified.out, h.verifies.short i κ fits _ out y e,
    decide_eq_true verified ▸ h.verifies.rules i y⟩, ?_⟩
  obtain ⟨_ | r, found, same⟩ := out <;> cases same.symm.trans e
  exact ⟨r.2, rfl, (h.asking i).length_queried hs.answers _ found r rfl,
    (h.asking i).checked_queried hs.answers _ found r rfl⟩

open Classical in
theorem solvesVerifiably :
    SolvesVerifiably x.prog x.verifier x.C κ (p.data i) (ModuleLattices.steps x.C (p.n i) (p.k i) κ)
    (ModuleLattices.certBits x.C (p.n i) (p.k i) κ) (p.ρ i) good :=
  ⟨(h.solvesRecording hs hκ sure).mono le_rfl fun _ => And.left,
    fun o => ⟨_, h.verifies.rules i o, fun accepted => sure _ (Verified.out (of_decide_eq_true accepted))⟩⟩

end SolvedBy

end FiltProblem

end QL
