/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartTwo
public import QL.P01.Zero.Runner
public import QL.P01.Zero.Trusted.Filtration
public import QL.Close.Format.Reading
import QL.Given.Interp.Proc
import QL.Close.Short.ToPoly
import QL.Given.Interp.Course
import QL.Close.Short.AskWord
import QL.Machine.Runs.Halting
import QL.Algo.Lattice.Basis.Poly
import Crypto.World.Weights

/-! # Any program that meets Corollary 9.9 answers the queries in Corollary 9.11 -/

public section

namespace QL

open Alg Crypto Filter
open scoped ENNReal

section
variable {α β : Type} [Enc α] [Enc β] {P : Prog Empty Empty} {ps : List ℕ} {input : List Crypto.Word} {T N m M : ℕ}
  {x : α} {y : β}

/-- The output does not depend on the constant. -/
theorem Maps.unique_of_any [Enc.Injective β] {C C' : ℕ} {y' : β} (h : Maps P C x y) (h' : Maps P C' x y') : y = y' :=
  have one := (h _ _ (gives_wordsOf x)).mono (le_max_left _ ((64 * (wordsOf x).length) ^ C'))
  have two := (h' _ _ (gives_wordsOf x)).mono (le_max_right ((64 * (wordsOf x).length) ^ C) _)
  one.2.unique two.2

private theorem outputWeight_mono_of_occurs {good good' : BitVec m → Prop}
    (h : ∀ r ∈ runs P ps T input m, r.weight ≠ 0 → good r.out → good' r.out) :
    outputWeight P ps T input good ≤ outputWeight P ps T input good' := by
  refine List.sum_le_sum fun r hr => ?_
  by_cases zero : r.weight = 0
  · simp [zero]
  · refine mul_le_mul_of_nonneg_left ?_ (Prog.run_weight_nonneg _ _ _ _ _ _ _ _ r hr)
    have := h r hr zero
    dsimp only
    split_ifs <;> simp_all

variable [Enc.Injective β] {good : β → Prop}

/-- With zero error, the output may be read on more bits. -/
private theorem Finds.outputWeight_eq (h : Finds P ps T input fun r : BitVec m => ∃ y, good y ∧ Says r y) (le : m ≤ M)
    (A : β → Prop) : (outputWeight P ps T input fun r : BitVec M => ∃ y, A y ∧ Says r y) =
      outputWeight P ps T input fun r : BitVec m => ∃ y, (A y ∧ good y) ∧ Says r y := by
  have pos : 0 < m := Nat.pos_of_ne_zero (by
    rintro rfl
    have never := outputWeight_le_zero_iff (P := P) (ps := ps) (T := T) (input := input)
      (bad := fun r : BitVec 0 => ∃ y, good y ∧ Says r y) |>.2 fun r _ _ ⟨_, _, spelt⟩ =>
        spelt.ne_zero (Subsingleton.elim ..)
    linarith [h.succeeds])
  have wide {r : BitVec M} {y : β} (spelt : Says (r.setWidth m) y) : Says r y := spelt.widen le fun i hi => by simp [hi]
  have right := outputWeight_le_zero_iff.1 ((outputWeight_setWidth le _).ge.trans
    (outputWeight_le_zero_iff (bad := fun r : BitVec m => ¬(r = 0 ∨ ∃ y, good y ∧ Says r y)) |>.2
      fun r hr occurs => not_not.2 (h.never_wrong r hr occurs)))
  rw [outputWeight_setWidth le]
  refine le_antisymm (outputWeight_mono_of_occurs fun r hr occurs ⟨y, mem, spelt⟩ => ?_)
    (outputWeight_mono fun r ⟨y, mem, spelt⟩ => ⟨y, mem.1, wide spelt⟩)
  obtain zero | ⟨y', isGood, spelt'⟩ := not_not.1 (right r hr occurs)
  · have first : r.out.getLsbD 0 = true := by
      simpa [bitList, -BitVec.getLsbD_eq_getElem] using (spelt.getElem (i := 0) (Nat.succ_pos _)).symm
    simpa [pos, first] using congrArg (·.getLsbD 0) zero
  · obtain rfl := spelt.unique (wide spelt')
    exact ⟨y, ⟨mem, isGood⟩, spelt'⟩

end

section
variable {α β : Type} [Enc α] [Enc β] {P : Prog Empty Empty} {x : α}

theorem P01.IsOutputLaw.unique {μ ν : PMF (Option β)} (h : P01.IsOutputLaw P x μ) (h' : P01.IsOutputLaw P x ν) :
    μ = ν :=
  PMF.ext_some fun y =>
    have ⟨_, one, two⟩ := ((h y).and (h' y)).exists
    (ENNReal.toReal_eq_toReal_iff' (μ.apply_ne_top _) (ν.apply_ne_top _)).1 (one.symm.trans two)

variable (x) in
/-- An execution on `x` for `T` steps, of whose output `T` bits are read. -/
@[expose] def RunQuery.on (T : ℕ) : RunQuery := ⟨[(wordsOf x).length], wordsOf x, T, T⟩

theorem Poly.runQuery_on {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i} {T : Γ.ι → ℕ} (input : Poly Γ x)
    (clock : PolyU Γ T) : Poly Γ fun i => RunQuery.on (x i) (T i) :=
  (input.wordsOf.un_length.cons .nil).mk (input.wordsOf.mk (clock.mk clock))

/-- Rewriting the output does not change the probability of «failure». -/
theorem _root_.PMF.toOuterMeasure_map_none {α β γ : Type} (ν : PMF α) (f : α → Option β) (g : β → γ) :
    (ν.map fun o => (f o).map g).toOuterMeasure {y | y = none} = ν.map f none := by
  rw [← PMF.toOuterMeasure_apply_singleton]
  exact (PMF.toOuterMeasure_map_apply ..).trans ((congrArg _ (Set.ext fun _ => Option.map_eq_none_iff)).trans
    (PMF.toOuterMeasure_map_apply _ _ {none}).symm)

/-- The law of the output of a program with zero error is read off an execution that is long enough. -/
theorem SolvesWithin.outputLaw [Enc.Injective β] {N : ℝ} {good : β → Prop} {T : ℕ}
    (h : SolvesWithin P (wordsOf x).length x N good) (le : N ≤ T) {ν}
    (law : (RunQuery.on x T).IsLaw P ν) :
    let μ : PMF (Option β) := ν.map (·.bind fun z => Common.said z.1)
    P01.IsOutputLaw P x μ ∧ μ none ≤ 1 / 2 ∧ ∀ y, μ (some y) ≠ 0 → good y := by
  intro μ
  obtain ⟨-, T₀, m, early, short, halts, finds⟩ := h _ (gives_wordsOf x)
  replace early : T₀ ≤ T := mod_cast early.trans le
  replace short : m ≤ T := mod_cast short.trans le
  have weight (A : β → Prop) : μ.toOuterMeasure {o | ∃ y, o = some y ∧ A y} = .ofReal
      (outputWeight P [(wordsOf x).length] T₀ (wordsOf x) fun r : BitVec m => ∃ y, (A y ∧ good y) ∧ Says r y) := by
    rw [← finds.outputWeight_eq short, ← halts.outputWeight_eq early, PMF.toOuterMeasure_map_apply]
    refine .trans (congrArg _ (Set.ext ?_)) (law.eq_outputProb fun r => ∃ y, A y ∧ Says r y)
    rintro (_ | ⟨r, j⟩) <;> simp [Common.said_eq_some, and_comm]
  have single (y : β) : μ (some y) = .ofReal
      (outputWeight P [(wordsOf x).length] T₀ (wordsOf x) fun r : BitVec m => ∃ z, (z = y ∧ good z) ∧ Says r z) := by
    rw [← weight, ← PMF.toOuterMeasure_apply_singleton]
    exact congrArg _ (by ext; simp)
  refine ⟨fun y => eventually_atTop.2 ⟨T, fun T' late => ?_⟩, ?_, fun y occurs => by_contra fun bad => occurs ?_⟩
  · rw [single, ENNReal.toReal_ofReal (outputWeight_nonneg _), ← finds.outputWeight_eq (short.trans late),
      halts.outputWeight_eq (early.trans late)]
    simp
  · have half : μ.prob {none}ᶜ ≥ 1 / 2 := by
      rw [show ({none}ᶜ : Set (Option β)) = {o | ∃ y, o = some y ∧ True} by ext o; cases o <;> simp, PMF.prob, weight,
        ENNReal.toReal_ofReal (outputWeight_nonneg _)]
      simpa using finds.succeeds
    rw [PMF.pr_compl, PMF.prob, PMF.toOuterMeasure_apply_singleton] at half
    rw [← ENNReal.toReal_le_toReal (μ.apply_ne_top _) (by simp)]
    norm_num
    linarith
  · rw [single, ENNReal.ofReal_eq_zero]
    exact outputWeight_le_zero_iff.2 fun _ _ _ ⟨_, ⟨same, isGood⟩, _⟩ => bad (same ▸ isGood)

end

theorem Room.budget {Γ : Ctx} {n k : Γ.ι → ℕ} (h : Room Γ n k) : PBd Γ fun i => budget (n i) (k i) :=
  h.units.of_le fun i => by
    have fourth : 1 ≤ Const.CD := Nat.zero_lt_of_lt Const.lt_CD
    have rank : 2 * k i ≤ 2 * max (k i) 2 := by omega
    have dim : 4 * (k i ^ 2 * ((n i).log2 + 1) + k i ^ 4) ≤ dimExp (n i) (k i) + 1 :=
      calc _ ≤ 1 * (2 * k i) ^ 2 * ((n i).log2 + 1) + 1 * (2 * k i) ^ 4 := by ring_nf; omega
        _ ≤ dimExp (n i) (k i) := by unfold dimExp; gcongr <;> omega
        _ ≤ _ := Nat.le_succ _
    refine Nat.pow_le_pow_right two_pos (le_add_right ((Nat.le_div_iff_mul_le (by decide)).2 ?_))
    exact le_trans (by nlinarith) (Nat.pow_le_pow_left dim 2)

namespace ModuleLattices

/-- The chain of an output, as a chain of sublattices. -/
@[expose] def spanned {r : ℕ} (y : List (List (Fin r → ℤ)) × List Bool) :
    List (Submodule ℤ (Fin r → ℤ)) × List Bool := (y.1.map (listSpan ℤ), y.2)

/-- An integer above the bound in Corollary 9.9. -/
private def allowance (C : ℕ) (x : FiltQuery) : ℕ := budgetTime (2 * C ^ 3, C) x.n x.k (wordsOf x).length

private theorem steps_le_allowance (C : ℕ) (X : ModuleLattice) :
    steps C X.n X.k (wordsOf X.data).length ≤ allowance C X.query := by
  rw [allowance, X.query_k, X.wordsOf_query]
  exact steps_le_budgetTime X.one_le_n

/-- The program is executed on the query, and its output is read. -/
private noncomputable def byRuns (C : ℕ) (t : ∀ q, Alg runSig (clockSig.Answer q)) (x : FiltQuery) :
    Alg runSig (Option (x.Chain × x.Cert)) :=
  (t (.on x (allowance C x))).bind fun o => .pure ((o.bind fun z => Common.said z.1).map spanned)

variable {Q V : Prog Empty Empty} {C₀ C : ℕ}

/-- The algorithm `stop` answers a query by an execution of `Q`; `K` are the laws of the answers. -/
structure ExecutedBy (Q : Prog Empty Empty) (stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert)))
    (K : ∀ x, PMF (certSig.Answer x)) : Prop where
  certifies : Certifies stop
  dist : ∀ x, (stop x).Dist runLaws (K x)
  law : ∀ X : ModuleLattice, ∃ μ, P01.IsOutputLaw Q X.data μ ∧ K X.query = μ.map (Option.map spanned)

theorem Filtration.exists_executedBy (h : Filtration Q V C) (verify : IsVerify V C₀) :
    ∃ stop K, ExecutedBy Q stop K := by
  obtain ⟨t, runner⟩ := exists_runner Q
  choose ν out law using runner.law
  have whole x := (out (.on x (allowance C x))).map fun o => ((o.bind fun z => Common.said z.1).map spanned :
    Option (x.Chain × x.Cert))
  have solves (X : ModuleLattice) := (h X _ (length_wordsOf_pos X.data)).outputLaw (steps_le_allowance C X)
    (ν := ν (.on X.query (allowance C X.query))) (by unfold RunQuery.on; rw [← X.wordsOf_query]; exact law _)
  have right (X : ModuleLattice) {r} (o : (byRuns C t X.query).Out runLaws.ans (some r)) :
      ∃ y, r = spanned y ∧ X.HasFiltration y.1 ∧ X.IsCertificate V C y.1 y.2 := by
    obtain ⟨z, occurs, read⟩ := (PMF.mem_support_map_iff ..).1 ((whole X.query).sure _ o)
    obtain ⟨y, said, rfl⟩ := Option.map_eq_some_iff.1 read
    exact ⟨y, rfl, ((solves X).2.2 y ((PMF.mem_support_map_iff ..).2 ⟨z, occurs, said⟩)).imp_left And.right⟩
  refine ⟨byRuns C t, _, ⟨⟨?_, fun x valid rank => ?_⟩, fun Γ x hx hp room => ?_, fun Γ x hx hp room => ?_⟩,
    fun x => (whole x).wp, fun X => ⟨_, (solves X).1, (PMF.map_comp _ _ (Option.map spanned)).symm⟩⟩
  · rintro x valid rank _ o r rfl
    obtain ⟨y, rfl, filtration, -, accepted⟩ := right (.ofValid valid rank) o
    refine ⟨(ModuleLattice.ofValid valid rank).hasFiltration_iff.1 filtration, by_contra fun rejected => ?_⟩
    cases accepted.unique_of_any (verify.rejects ⟨.ofValid valid rank, y⟩ rejected)
  · exact ((whole x).prob _).trans_le ((PMF.toOuterMeasure_map_none ..).trans_le (solves (.ofValid valid rank)).2.1)
  · refine .of_le ((((room.pow C).mul (((PBd.const 2).mul hp.leafCount).pow C)).mul (.const 2)).add (.const 1))
      fun i w ⟨_, o⟩ => ?_
    obtain ⟨y, ⟨⟩, -, short, -⟩ := right (.ofValid (hx i).1 (hx i).2) o
    refine (leafCount_le_mul (k := 2) fun b _ => by cases b <;> simp [leafCount]).trans ?_
    refine Nat.add_le_add_right (Nat.mul_le_mul_right 2 (short.trans (Nat.mul_le_mul (le_of_eq ?_) ?_))) 1
    exacts [by rw [mul_comm C, pow_mul]; rfl, Nat.pow_le_pow_left
      ((congrArg _ (ModuleLattice.ofValid (hx i).1 (hx i).2).bitsOf_query).ge.trans (length_bitsOf_le (x i))) C]
  · have time : PolyU Γ fun i => allowance C (x i) :=
      un_budgetTime _ ((FiltQuery.poly_n hp).budgetExp hp.un_filtQuery_k.toPoly) room.budget hp.un_wordBits
    have query := Poly.runQuery_on hp time
    have rows := PolyEnum.fin hp.un_filtQuery_r
    refine (runner.served.call (q := fun i => .on (x i) (allowance C (x i))) query fun _ => trivial).map ?_
    refine (Poly.var.option_bind (ProgramTable.poly_said
      (((PolyDec.pi rows .int).list.list.prod PolyDec.bool.list).weaken⁺) time.weaken⁺ Poly.var.fst)).option_map ?_
    exact (Poly.var.fst.list_map (poly_listSpan rows.weaken⁺ .var)).mk Poly.var.snd

end ModuleLattices

end QL
