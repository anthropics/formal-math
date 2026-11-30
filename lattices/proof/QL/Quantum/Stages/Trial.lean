/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Socket
import QL.Quantum.Stages.Rules.Family
public import QL.Quantum.Stages.Rules.Basic
import QL.Quantum.Stages.Rules.Forms

/-! # The outputs of a circuit that starts from `|0⟩`: which occur, and their distribution -/

public section

namespace QL

open Crypto Matrix Staged
open scoped ENNReal

namespace Trial

variable {Y Z T : Type} (R : Trial Y)

/-- The output `y` belongs to a basis state of nonzero amplitude. -/
@[expose] def Occurs (y : Y) : Prop := ∃ t, R.amp t ≠ 0 ∧ R.out t = y

variable {R} {μ μ' : PMF Y} {L : Y → Trial Z}

@[simp] theorem amp_shown (v : Y → BinaryTree) (t : R.T) : (R.shown v).amp t = R.amp t :=
  congrFun₂ (mat_seq_holds ..) t ()

@[simp] theorem amp_measured (v : Y → BinaryTree) (t : R.T) : (R.measured v).amp t = R.amp t :=
  (amp_shown (R := R.shown v) v t).trans (amp_shown v t)

@[simp] theorem amp_pure (y : Y) (t : Unit) : (pure y).amp t = 1 := ite_eq_left rfl

@[simp] theorem amp_bind (x : Σ t, (L (R.out t)).T) : (R.bind L).amp x = R.amp x.1 * (L _).amp x.2 := by
  classical
  obtain ⟨t, t'⟩ := x
  have next := congrFun (mat_map_seq (fun t => ⟨t, ()⟩) (ctl fun t => (L (R.out t)).circuit)) ⟨t, t'⟩
  rw [mat_ctl] at next
  refine (finsum_eq_single _ t fun s ne => ?_).trans ((mul_comm ..).trans (congrArg _ ?_))
  · exact mul_eq_zero_of_left
      ((congrFun next s).trans (blockDiagonal'_apply_ne (fun k => (L (R.out k)).circuit.mat) t' () ne.symm)) _
  · exact (congrFun next t).trans (blockDiagonal'_apply_eq (fun k => (L (R.out k)).circuit.mat) t t' ())

@[simp] theorem occurs_map {f : Y → Z} {z} : (R.map f).Occurs z ↔ ∃ y, R.Occurs y ∧ f y = z :=
  ⟨fun ⟨t, ne, e⟩ => ⟨_, ⟨t, ne, rfl⟩, e⟩, fun ⟨_, ⟨t, ne, e⟩, e'⟩ => ⟨t, ne, (congrArg f e).trans e'⟩⟩

@[simp] theorem occurs_keeping [Enc Y] {y} : R.keeping.Occurs y ↔ R.Occurs y := .rfl

@[simp] theorem occurs_shown {v : Y → BinaryTree} {y} : (R.shown v).Occurs y ↔ R.Occurs y :=
  exists_congr fun t => and_congr_left' (amp_shown (R := R) v t).congr_left.not

@[simp] theorem occurs_measured {v : Y → BinaryTree} {y} : (R.measured v).Occurs y ↔ R.Occurs y :=
  (occurs_shown (R := R.shown v) (v := v)).trans occurs_shown

@[simp] theorem occurs_pure {y y' : Y} : (pure y).Occurs y' ↔ y = y' :=
  ⟨fun ⟨_, _, e⟩ => e, fun e => ⟨(), by simp, e⟩⟩

@[simp] theorem occurs_bind {z} : (R.bind L).Occurs z ↔ ∃ y, R.Occurs y ∧ (L y).Occurs z := by
  refine ⟨fun ⟨x, ne, e⟩ => ?_, ?_⟩
  · replace ne := amp_bind x ▸ ne
    exact ⟨_, ⟨x.1, left_ne_zero_of_mul ne, rfl⟩, x.2, right_ne_zero_of_mul ne, e⟩
  · rintro ⟨_, ⟨t, ne, rfl⟩, t', ne', e⟩
    exact ⟨⟨t, t'⟩, (amp_bind (L := L) ⟨t, t'⟩).symm ▸ mul_ne_zero ne ne', e⟩

theorem each_eq_iter [Enc Y] (R : ℕ → Trial Y) (n : ℕ) : each n (fun i => R i) = iter (S := fun l => Fin l → Y)
    (keeping (pure nofun)) (fun l y => keeping ((R l).map (Fin.snoc (α := fun _ => Y) y))) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (bind · _) ih

theorem occurs_each [Enc Y] {n : ℕ} {R : Fin n → Trial Y} {y} (h : (each n R).Occurs y) (i) : (R i).Occurs (y i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨x, hx, h⟩ := occurs_bind.1 h
    obtain ⟨a, ha, rfl⟩ := occurs_map.1 (occurs_keeping.1 h)
    induction i using Fin.lastCases with
    | last => simpa using ha
    | cast i => exact (Fin.snoc_castSucc (α := fun _ => Y) a x i).symm ▸ ih hx i

namespace HasLaw

theorem unique (h : R.HasLaw μ) (h' : R.HasLaw μ') : μ = μ' := PMF.ext fun y => (h y).trans (h' y).symm

/-- The law of a trial that has one. -/
@[expose] noncomputable def _root_.QL.Trial.law [Nonempty Y] (R : Trial Y) : PMF Y :=
  @Classical.epsilon _ ⟨.pure Classical.ofNonempty⟩ R.HasLaw

theorem law [Nonempty Y] (h : R.HasLaw μ) : R.HasLaw R.law := Classical.epsilon_spec ⟨μ, h⟩

theorem law_eq [Nonempty Y] (h : R.HasLaw μ) : R.law = μ := h.law.unique h

theorem mem_support (h : R.HasLaw μ) {y} : y ∈ μ.support ↔ R.Occurs y := by
  simp [h y, Occurs, and_comm, eq_comm (a := y)]

theorem tsum_mul (h : R.HasLaw μ) (f : Y → ℝ≥0∞) : ∑' y, μ y * f y = ∑' t, .ofReal (‖R.amp t‖ ^ 2) * f (R.out t) := by
  simp only [h _, ← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_comm.trans
    (tsum_congr fun t => (tsum_eq_single (R.out t) fun y ne => by simp [ne]).trans (by simp))

theorem of_tsum (h : ∀ f : Y → ℝ≥0∞, ∑' y, μ y * f y = ∑' t, .ofReal (‖R.amp t‖ ^ 2) * f (R.out t)) : R.HasLaw μ := by
  classical
  intro y
  simpa [Pi.single_apply, eq_comm (a := y)] using h (Pi.single y 1)

theorem born [Fintype T] [Nonempty T] {C : Staged Unit T} (one : Quantum.nsq (C.mat · ()) = 1) (out : T → Y) :
    (born C out).HasLaw ((Ket.born (C.mat · ())).map out) := fun _ =>
  (PMF.map_apply ..).trans (tsum_congr fun t => congrArg (@ite _ _ (_) · 0)
    ((PMF.ofReal_real _ t).symm.trans (congrArg _ (Ket.born_real one t))))

theorem pure (y : Y) : (pure y).HasLaw (.pure y) := of_tsum fun f => by
  rw [tsum_eq_single y fun _ ne => by simp [ne],
    tsum_eq_single (show (Trial.pure y).T from ()) fun _ ne => (ne rfl).elim,
    amp_pure]
  simp [Trial.pure]

theorem leaving (h : R.HasLaw μ) (c) : (R.leaving c).HasLaw μ := h

theorem keeping [Enc Y] (h : R.HasLaw μ) : R.keeping.HasLaw μ := h

theorem shown (h : R.HasLaw μ) (v : Y → BinaryTree) : (R.shown v).HasLaw μ := fun y =>
  (h y).trans (tsum_congr fun t => by rw [amp_shown]; rfl)

theorem measured (h : R.HasLaw μ) (v : Y → BinaryTree) : (R.measured v).HasLaw μ := (h.shown v).shown v

/-- The principle of deferred measurement (the text after P01 Definition A.8): a circuit that is controlled by the
output so far has the law of the two executions, one after the other. -/
theorem bind (h : R.HasLaw μ) {ν : Y → PMF Z} (hL : ∀ y, R.Occurs y → (L y).HasLaw (ν y)) :
    (R.bind L).HasLaw (μ.bind ν) := of_tsum fun f => by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc]
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_left, h.tsum_mul]
  refine .trans (tsum_congr fun t => ?_) (ENNReal.tsum_sigma' _).symm
  simp only [amp_bind, norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc, ENNReal.tsum_mul_left]
  by_cases zero : R.amp t = 0
  · simp [zero]
  · rw [(hL _ ⟨t, zero, rfl⟩).tsum_mul]; rfl

theorem map (h : R.HasLaw μ) (f : Y → Z) : (R.map f).HasLaw (μ.map f) := fun z => by
  classical
  simpa [PMF.map_apply, Trial.map, amp] using h.tsum_mul fun y => if z = f y then 1 else 0

/-- The output matters only where the amplitude is not zero. -/
theorem congr_out (h : R.HasLaw μ) {out : R.T → Y} (e : ∀ t, R.amp t ≠ 0 → out t = R.out t) :
    HasLaw { R with out } μ := fun y => (h y).trans (tsum_congr fun t => by
  by_cases zero : R.amp t = 0
  · simp [show amp { R with out } t = 0 from zero, zero]
  · rw [← e t zero]; rfl)

theorem each [Enc Y] {n : ℕ} {R : Fin n → Trial Y} {μ : Fin n → PMF Y} (h : ∀ i, (R i).HasLaw (μ i)) :
    (each n R).HasLaw (.pi μ) := by
  induction n with
  | zero => exact (PMF.ext fun x => by simp [PMF.pi_apply, funext_iff] : PMF.pure nofun = .pi μ) ▸ (pure _).keeping
  | succ n ih => exact PMF.pi_snoc μ ▸ (ih fun i => h i.castSucc).bind fun _ _ => ((h _).map _).keeping

end HasLaw

end Trial

/-- The output of a job has the distribution of the output of the circuit that it carries out. -/
theorem Job.Runs.hasLaw [Phase] {Y : Type} {J : Job} {out : List Bool → Y} {R : Trial Y} (h : J.Runs out R)
    (wf : Circ.WF J.gates) : R.HasLaw (J.law.map out) := .of_tsum fun f => by
  obtain ⟨lay, c, read⟩ := h
  have all := Acts.fuse_forward c
  obtain ⟨F, z, supp, places, run⟩ := all.run () () _ rfl
  rw [Gate.run_ops, ← wf.gatesOp_mulVec, Amp.ket_eq] at run
  have one : Quantum.nsq (gatesOp J.gates *ᵥ Ket.ket fun _ => false) = 1 := by
    rw [Quantum.nsq_mulVec_of_isometry _ wf.isUnitary, Ket.nsq_ket]
  have prob v : gatesLaw J.gates v = .ofReal (‖(∑ t ∈ F, R.amp t • Amp.ket (z t)) v‖ ^ 2) :=
    (PMF.ofReal_real _ v).symm.trans (congrArg _ ((Ket.born_real one v).trans (run ▸ rfl)))
  simp only [Job.law, PMF.tsum_map_mul, prob]
  exact Amp.tsum_sum_ket (all.apart.injOn places) supp fun t ht => congrArg f (read t _ (places t ht))

end QL
