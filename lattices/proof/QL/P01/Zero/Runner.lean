/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Heed.Heard
public import QL.Quantum.Staged.Long.StreamSolve
import QL.Quantum.Heed.Program
import QL.Quantum.Heed.Parts
import QL.Machine.Runs.Markov
import QL.Machine.Runs.Halting
import Batteries.Data.BitVec.Lemmas
import QL.Data.Read.Decode

/-! # A given program as a subroutine: it is executed for a given number of steps -/

public section

namespace QL

open Crypto Alg QL.BinaryTree
open scoped ENNReal

namespace RunQuery

variable {q : RunQuery} {A : Prog Empty Empty} {μ : PMF (Option (BitVec q.m × ℕ))}

namespace IsLaw

variable (h : q.IsLaw A μ)
include h

omit h in
/-- The output `y` within `j + 1` steps: within `j` steps, or in exactly `j + 1` steps. -/
theorem le_succ (y : BitVec q.m) (j : ℕ) : μ.toOuterMeasure {o | ∃ i ≤ j + 1, o = some (y, i)} =
    μ.toOuterMeasure {o | ∃ i ≤ j, o = some (y, i)} + μ (some (y, j + 1)) := by
  rw [← μ.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
    PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
  refine tsum_congr fun o => .trans ?_ (congrFun (Set.indicator_union_of_disjoint (by simp) _) o)
  congr
  ext
  simp only [Nat.le_succ_iff, or_and_right, exists_or, exists_eq_left]
  rfl

/-- No execution takes more than `T` steps. -/
theorem le_T {y j} (occurs : μ (some (y, j)) ≠ 0) : j ≤ q.T := by
  by_contra! late
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt late)
  have same := le_succ (μ := μ) y j
  rw [h, h, min_eq_right late.le, min_eq_right (Nat.le_of_lt_succ late), eq_comm] at same
  exact occurs ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (same.trans (add_zero _).symm))

theorem unique {μ'} (h' : q.IsLaw A μ') : μ = μ' := PMF.ext_some fun (y, j) => by
  cases j with
  | zero => simpa [PMF.toOuterMeasure_apply_singleton] using (h y 0).trans (h' y 0).symm
  | succ j =>
    have same := (le_succ (μ := μ) y j).symm.trans (((h y _).trans (h' y _).symm).trans (le_succ y j))
    rwa [h, h', ENNReal.add_right_inj ENNReal.ofReal_ne_top] at same

/-- The law of the output. -/
private theorem map_fst (y) :
    μ.map (Option.map Prod.fst) (some y) = .ofReal (outputWeight A q.ps q.T q.input (· = y)) := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, ← min_self q.T, ← h]
  refine μ.toOuterMeasure_apply_eq_of_inter_support_eq (Set.ext ?_)
  rintro (_ | ⟨_, j⟩)
  · simp
  · simpa using fun occurs _ => h.le_T occurs

theorem eq_outputProb (good : BitVec q.m → Prop) :
    μ.toOuterMeasure {o | ∃ z, o = some z ∧ good z.1} = .ofReal (outputWeight A q.ps q.T q.input good) := by
  classical
  have forget : {o | ∃ z : _ × ℕ, o = some z ∧ good z.1} = Option.map Prod.fst ⁻¹' {o | ∃ y, o = some y ∧ good y} :=
    Set.ext (by rintro (_ | _) <;> simp)
  rw [forget, ← PMF.toOuterMeasure_map_apply, outputWeight_eq_sum,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => ite_nonneg (outputWeight_nonneg _) le_rfl]
  have outputs := h.map_fst
  generalize μ.map (Option.map Prod.fst) = ν at outputs
  simp [PMF.toOuterMeasure_apply_fintype, Set.indicator_apply, apply_ite ENNReal.ofReal, outputs]

/-- The law of what is read off the output of an execution that ends. -/
theorem tv_le {α : Type} (ends : μ none = 0) (read : BitVec q.m → α) {f : Option (BitVec q.m × ℕ) → α}
    (reads : ∀ z, f (some z) = read z.1) {ν : PMF α} {ε : ℝ}
    (close : ∀ E, |outputWeight A q.ps q.T q.input (read · ∈ E) - ν.prob E| ≤ ε) : (μ.map f).totalVariation ν ≤ ε := by
  refine PMF.tv_le_of_pr _ _ fun E => le_trans ?_ (sub_le_iff_le_add'.1 (le_of_abs_le (close E)))
  refine ENNReal.toReal_le_of_le_ofReal (outputWeight_nonneg _) ((PMF.toOuterMeasure_map_apply ..).trans_le
    ((μ.toOuterMeasure_mono ?_).trans (h.eq_outputProb _).le))
  rintro (_ | z) ⟨mem, occurs⟩
  exacts [(occurs ends).elim, ⟨z, rfl, reads z ▸ mem⟩]

private theorem none_le_sub : μ none ≤ 1 - .ofReal (outputWeight A q.ps q.T q.input fun _ : BitVec q.m => True) := by
  have parts : μ none + μ.toOuterMeasure {o | ∃ z, o = some z ∧ True} = 1 := by
    rw [← μ.tsum_coe, PMF.toOuterMeasure_apply, ENNReal.tsum_eq_add_tsum_ite (f := μ) none]
    refine congrArg _ (tsum_congr ?_)
    rintro (_ | ⟨_, _⟩) <;> simp
  exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top (h.eq_outputProb _ ▸ parts.le)

theorem none_eq_zero (ends : EndsWithin A q.ps q.input q.T) : μ none = 0 := by
  have all : outputWeight A q.ps q.T q.input (fun _ : BitVec q.m => True) = 1 :=
    (outputWeight_setWidth q.m.zero_le fun _ => True).symm.trans ends
  simpa [all] using h.none_le_sub

variable {N : ℝ} {good : BitVec q.m → Prop} (vegas : LasVegasIn A q.ps q.input N good)
include vegas

theorem good_of_ne_zero {z} (occurs : μ (some z) ≠ 0) : good z.1 := by
  by_contra bad
  have never := (h.eq_outputProb (· = z.1)).trans (ENNReal.ofReal_eq_zero.2
    (outputWeight_le_zero_iff.2 fun r mem weight out => bad (out ▸ vegas.correct _ r mem weight)))
  exact Set.disjoint_left.1 ((μ.toOuterMeasure_apply_eq_zero_iff _).1 never) occurs ⟨z, rfl, rfl⟩

theorem none_le : μ none ≤ .ofReal (N / (q.T + 1)) := by
  refine h.none_le_sub.trans (tsub_le_iff_left.2 ?_)
  refine le_trans ?_ ENNReal.ofReal_add_le
  exact ENNReal.one_le_ofReal.2 (sub_le_iff_le_add.1 (vegas.one_sub_le q.T))

end IsLaw

end RunQuery

/-- The algorithms `t q` execute the program `A`. -/
structure Runner (A : Prog Empty Empty) (t : ∀ q, Alg runSig (clockSig.Answer q)) : Prop where
  served : Served (S := clockSig) ⊤ (fun _ q o => ∀ z ∈ o, z.2 ≤ q.T) t 1 1
  runs : ∀ q, ∃ J out M μ, t q = Stream.run J out ∧ J.Reacts M μ ∧ q.IsLaw A (μ.map out) ∧
    ∀ s l, J.Heard s l → q.seen A l (some (out s))

theorem Runner.law {A t} (h : Runner A t) (q : RunQuery) : ∃ μ, (t q).OutLaw μ ∧ q.IsLaw A μ :=
  have ⟨_, _, _, _, run, reacts, law, _⟩ := h.runs q
  ⟨_, run ▸ Stream.outLaw_run .., reacts.law_eq ▸ law⟩

open Deferred

/-- The answer is read off the bits. -/
private def readAnswer (m : ℕ) (l : List Bool) : Option (BitVec m × ℕ) :=
  (dec (parse l.tail).hd : Option (ℕ × ℕ)).map fun z => (.ofNat m z.1, z.2)

private theorem readAnswer_of_prefix {m : ℕ} {y : Option (BitVec m × ℕ) × List Snapshot} {l : List Bool}
    (h : true :: bitsOf y <+: l) : readAnswer m l = y.1 := by
  obtain ⟨rest, rfl⟩ := h
  obtain ⟨o, states⟩ := y
  have code : (parse (true :: bitsOf (o, states) ++ rest).tail).hd = enc (o.map fun z => (z.1.toNat, z.2)) :=
    (congrArg hd (parse_prefixCode_append ..)).trans (by cases o <;> rfl)
  rw [readAnswer, code, dec_enc]
  cases o <;> simp

theorem exists_runner (A : Prog Empty Empty) : ∃ t, Runner A t := by
  have hq : Poly (Ctx.asked clockSig ⊤) fun q => (q.1.ps.map UnaryNumber.mk, q.1.input, UnaryNumber.mk q.1.T,
      UnaryNumber.mk q.1.m) :=
    ⟨.inp, .sz⟩
  have hT : PolyU (Ctx.asked clockSig ⊤) fun q => q.1.T := hq.snd.snd.fst
  have hm : PolyU (Ctx.asked clockSig ⊤) fun q => q.1.m := hq.snd.snd.snd
  obtain ⟨J, tell, hJ, drives⟩ := RunQuery.exists_drives A (Γ := .asked clockSig ⊤) (q := (·.1))
    (fun _ hn => hn.exists_polyU hq.un_leafCount) hq hq
  have reacts q := (drives q).2.2.reacts fun k hk => hasLaw_plot (Nat.le_of_succ_le hk)
  have reads q l h run := readAnswer_of_prefix ((drives q).2.1 l h run)
  have feas : Feas _ (fun _ => runAns) fun q => (J q).run (readAnswer q.1.m) := .stream hJ
    (((PolyDec.nat.prod .nat).option.feed Ctx.Le.refl.ext Poly.var.list_tail.val_parse.val_hd).option_map
      ((Poly.bv_ofNat hm.weaken.weaken Poly.var.fst).mk Poly.var.snd))
  have sized : Sized _ (fun _ => 0) (fun _ => 0) fun q => (J q).run (readAnswer q.1.m) :=
    .intro ((PolyU.bd (n := fun q => (J q).b) (PolyT.hd hJ)).max (hT.bd.add (.const 1))) fun q =>
      Stream.asks_run ⟨le_max_left .., .inr ⟨by omega, _, (reacts q).mono (by omega)⟩⟩
  have law (q : (Ctx.asked clockSig ⊤).ι) : q.1.IsLaw A ((J q).law.map (readAnswer q.1.m)) := by
    rw [(reacts q).law_eq, PMF.map_comp]
    exact q.1.isLaw_walk A (reads q)
  have timely q o (occurs : o ∈ ((J q).law.map (readAnswer q.1.m)).support) : ∀ z ∈ o, z.2 ≤ q.1.T := by
    rintro z rfl
    exact (law q).le_T occurs
  obtain ⟨t, served, -, run, -⟩ := exists_served (S := clockSig) (ans := fun _ q o => ∀ z ∈ o, z.2 ≤ q.T) (ans₀ := ⊤)
    (L := fun _ => Set.univ) (M := 1) (W' := 1) feas sized
    (((Small.bitVec hm.bd).prod (.nat_le hT.toPoly)).option.mono fun q o occurs z e => ⟨trivial, timely q o occurs z e⟩)
    (fun _ => by simp) (fun _ => by simp) 0 timely (fun _ _ _ => trivial) fun _ => trivial
  refine ⟨t, served, fun q => ⟨_, _, _, _, run ⟨q, trivial⟩, reacts _, (reacts _).law_eq ▸ law ⟨q, trivial⟩,
    fun s l heard => ?_⟩⟩
  · obtain ⟨cells, reported, drives⟩ := drives ⟨q, trivial⟩
    obtain ⟨orders, h, acts, run, rfl, carried, events⟩ := parts_of_heard drives cells heard
    obtain ⟨past, timed, takes, noted⟩ := RunQuery.Orders.timed run
    refine .inr ⟨_, ⟨_, past, _, acts, _, _, timed, takes, noted, carried, ?_, events⟩, ?_⟩
    · simpa [Says, bitList, BitVec.getElem_ofFnLE] using reported _ _ run
    · rintro _ ⟨⟩
      exact reads _ _ _ run

end QL
