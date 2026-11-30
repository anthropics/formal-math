/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Universal.Jobs
public import QL.Consistency.Runs.Enacting
public import QL.Consistency.Runs.Given
import QL.Close.Law.Ledger
import QL.Quantum.Built.Universal.Applying
import QL.Quantum.Stages.Purifies
import QL.Quantum.Built.Applied
import QL.Quantum.Built.Universal.Potential
import QL.Quantum.Stages.Rules.Forms

/-! # Circuits of given programs, and universal circuits, have the law of the algorithm -/

public section

/-! ## Circuits of given programs -/

namespace QL

open Common Cryptography Matrix Staged Caller Crypto Quantum Ket

section
variable {a o r : ℕ} {𝓢 : Socket a o} [finite : Fintype 𝓢.W] [decide : DecidableEq 𝓢.W]

/-- The state after a run on `k`. -/
private noncomputable abbrev Socket.column (k : Fin a → Bool) (v : (Fin o → Bool) × 𝓢.W) : ℂ :=
  (𝓢.circuit k).mat v (fun _ => false, 𝓢.zero)

private theorem Socket.nsq_column {k} (unitary : IsUnitary (𝓢.circuit k).mat) : nsq (𝓢.column k) = 1 := by
  have column : (𝓢.circuit k).mat *ᵥ ket (fun _ => false, 𝓢.zero) = 𝓢.column k := by simp [ket, funext_iff]
  rw [← column, nsq_mulVec_of_isometry _ unitary, nsq_ket]

private theorem Caller.after_ket {W T : Type} [Fintype W] [DecidableEq W]
    (C : Staged (Unit × (Fin r → W)) (T × (Fin r → W))) (z : W) (q) : after C (ket z) q = C.mat q ((), fun _ => z) := by
  simp [after, tensorOfFamily_single, mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply]

/-- The registers start in the basis state `z`. -/
theorem Caller.HasLaw.trial {W Y : Type} [Fintype W] [DecidableEq W] {R : Caller W r Y} {z : W} {μ}
    (h : R.HasLaw (ket z) μ) : (R.trial z).HasLaw μ := .of_tsum fun f => by
  have amp (p : R.T × (Fin r → W)) : (R.trial z).amp p = after R.circuit (ket z) p :=
    (congrFun₂ (mat_map_seq ..) ..).trans (after_ket ..).symm
  refine (Trial.HasLaw.tsum_mul h f).trans (.trans (tsum_congr fun t => ?_) ENNReal.tsum_prod'.symm)
  have reduced : ‖(seen (after R.circuit (ket z)) R.out).amp t‖ ^ 2 = nsq fun g => after R.circuit (ket z) (t, g) := by
    simp [Trial.amp, reduced, Real.sq_sqrt (nsq_nonneg _)]
  rw [reduced, nsq, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, tsum_fintype, Finset.sum_mul]
  exact Finset.sum_congr rfl fun g _ => by rw [amp]; rfl

private theorem Socket.hasLaw_run {k} (unitary : IsUnitary (𝓢.circuit k).mat) :
    (𝓢.run k).HasLaw (ket 𝓢.zero) ((@Ket.born _ _ ⟨(fun _ => false, 𝓢.zero)⟩ (𝓢.column k)).map Prod.fst) := by
  have : Nonempty 𝓢.W := ⟨𝓢.zero⟩
  have state (q : (Fin o → Bool) × (Fin 1 → 𝓢.W)) :
      after (𝓢.run k).circuit (ket 𝓢.zero) q = 𝓢.column k (q.1, q.2 0) := by
    refine (after_ket ..).trans ?_
    simp only [run, Caller.born, mat_settled, mat_seq, mat_call, mat_beside, mat_map]
    refine mul_apply.trans ?_
    simp [Fintype.sum_prod_type, one_apply, Hole.atReg, Fin.eq_zero, funMatrix_apply]
  let place : (Fin o → Bool) × (Fin 1 → 𝓢.W) ≃ (Fin o → Bool) × 𝓢.W := (Equiv.refl _).prodCongr (.funUnique ..)
  refine HasLaw.of_sum (R := 𝓢.run k) (nsq_column unitary) (F := (.univ : Finset ((Fin o → Bool) × _))) (z := place) ?_
    place.injective.injOn (fun q off => (off (Finset.mem_univ (α := (Fin o → Bool) × _) q)).elim) fun _ _ => rfl
  refine (Finset.univ_sum_single _).symm.trans ((place.sum_comp _).symm.trans (Finset.sum_congr rfl fun q _ => ?_))
  ext v
  refine .trans ?_ (congrArg (· * _) (state q).symm)
  simp [Pi.single_apply, place, Prod.map]

variable {W X : Type} {code : X → Fin a → Bool} {R : X → Caller W r (Fin o → Bool)}
  {start : (Fin r → W) → 𝓢.W}

/-- Whatever the input register holds, a run has a law. -/
theorem Socket.ImplementsOn.exists_law (h : 𝓢.ImplementsOn code R start) (k) :
    ∃ μ, (𝓢.run k).HasLaw (ket 𝓢.zero) μ := by
  obtain ⟨fin, dec, lay, compiles, -⟩ := h
  obtain rfl : fin = finite := Subsingleton.elim ..
  obtain rfl : dec = decide := Subsingleton.elim ..
  exact ⟨_, Socket.hasLaw_run (compiles.extends.unitary k)⟩

/-- CONSISTENCY of `Socket.ImplementsOn`: a run on `code x` has the law of `R x`. -/
theorem Socket.ImplementsOn.same_law (h : 𝓢.ImplementsOn code R start) [Fintype W] [DecidableEq W] {z : W}
    (zero : start (fun _ => z) = 𝓢.zero) (x : X) :
    ∃ μ, (R x).HasLaw (ket z) μ ∧ (𝓢.run (code x)).HasLaw (ket 𝓢.zero) μ := by
  obtain ⟨fin, dec, lay, compiles, out⟩ := h
  obtain rfl : fin = finite := Subsingleton.elim ..
  obtain rfl : dec = decide := Subsingleton.elim ..
  have H := compiles.extends
  have : Nonempty 𝓢.W := ⟨𝓢.zero⟩
  let first : Unit × (Fin r → W) := ((), fun _ => z)
  have laid : some (code x, fun _ : Fin o => false, start first.2) = some (code x, fun _ => false, 𝓢.zero) := by
    rw [zero]
  choose! f hf using fun t => (H.entry (x := x) (a := first) laid t : _ → ∃ v, _)
  have inj : Set.InjOn f {t | (R x).circuit.mat t first ≠ 0} := fun t ht t' ht' same =>
    eq_of_heq (Sigma.mk.inj (H.apart (x := x) (x' := x) (a := first) (a' := first) laid laid (fun _ => rfl) ht ht'
      (hf t ht).1 (same ▸ (hf t' ht').1))).2
  have few : {t | (R x).circuit.mat t first ≠ 0}.Finite := .of_injOn (Set.mapsTo_univ ..) inj Set.finite_univ
  refine ⟨_, HasLaw.of_sum (nsq_column (H.unitary _)) (F := few.toFinset) (z := f) ?_ (by simpa using inj)
    (by simp [after_ket, first]) fun q hq => out x q _ (hf q (by simpa using hq)).1, hasLaw_run (H.unitary _)⟩
  funext v
  simp only [after_ket, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases nothing : column (code x) v = 0
  · refine nothing.trans (Finset.sum_eq_zero fun q hq => ?_).symm
    have hq : (R x).circuit.mat q first ≠ 0 := by simpa using hq
    have elsewhere : v ≠ f q := fun e => hq ((hf q hq).2.symm.trans (by simpa only [e] using nothing))
    simp [elsewhere]
  · obtain ⟨q, hq, at_v⟩ := H.onto (x := x) (a := first) laid v nothing
    obtain rfl : f q = v := (Prod.mk.inj (Option.some.inj ((hf q hq).1.symm.trans at_v))).2
    have others q' (hq' : q' ∈ few.toFinset) (ne : q' ≠ q) : f q ≠ f q' := fun e =>
      ne (inj (by simpa using hq') hq e.symm)
    rw [Finset.sum_eq_single_of_mem q (by simpa using hq) fun q' hq' ne => by simp [others q' hq' ne]]
    simpa using (hf q hq).2

end

variable {a₀ o₀ a o a' o' : ℕ} {𝓢₀ : Socket a₀ o₀} {𝓢 : Socket a o} {𝓢' : Socket a' o'} [Fintype 𝓢.W] [DecidableEq 𝓢.W]
  [Fintype 𝓢'.W] [DecidableEq 𝓢'.W] {ok : QuantumCircuit → Prop}

/-- CONSISTENCY of `applying`: the answer to a well-formed circuit is its outcome. -/
theorem Common.applying.hasLaw [DecidableEq 𝓢₀.W] [Fintype 𝓢₀.W] (h : applying ok 𝓢₀ 𝓢) {C : QuantumCircuit} (hC : ok C)
    (wf : C.WellFormed) : (𝓢.answer reading C).HasLaw (ket 𝓢.zero) ((outcome C).map some) := by
  obtain ⟨N, room, implements⟩ := h
  obtain ⟨gates, fits, spelt⟩ := room C hC
  obtain ⟨μ, printed, law⟩ := implements.same_law (z := 𝓢₀.zero) rfl ⟨C, hC⟩
  obtain rfl := printed.unique ((HasLaw.of (wf.hasLaw_applied gates)).map _)
  refine (congrArg _ ?_).mpr (law.map fun y => if (bitsOf C).length ≤ a then reading (.ofFn y) else none)
  rw [PMF.map_comp]
  refine PMF.bind_congr_support fun y hy => congrArg PMF.pure (Eq.symm ?_)
  obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  refine (ite_eq_left fits).trans (reading_eq_some.2 ?_)
  have room := spelt _ (List.length_ofFn (f := fun k => z k))
  refine List.prefix_iff_eq_take.2 (List.ext_getElem (by simp; omega) fun i within _ => ?_)
  simp [List.getElem?_eq_getElem within]

private theorem Common.applying.exists_law (h : applying ok 𝓢₀ 𝓢) (C : QuantumCircuit) :
    ∃ μ : PMF (Option (List Bool)), (𝓢.answer reading C).HasLaw (ket 𝓢.zero) μ :=
  have ⟨_, _, implements⟩ := h
  have ⟨_, law⟩ := implements.exists_law _
  ⟨_, law.map _⟩

variable {I O : Type} [Enc I] [Enc O] {R : I → Text outcomeSig (Option O)}

/-- CONSISTENCY of `running`: the answer to `x` has the law of `R x` with the answers of the given circuit. -/
theorem running.hasLaw (h : running R 𝓢 𝓢') {F : QuantumCircuit → PMF (Option (List Bool))}
    (answers : ∀ C, (𝓢.answer reading C).HasLaw (ket 𝓢.zero) (F C)) (x : I) :
    (𝓢'.answer reading x).HasLaw (ket 𝓢'.zero) ((R x).party.call F) := by
  obtain ⟨r, E, ⟨-, -, 𝓡, start, same, zero, implements⟩, enacts⟩ := h
  cases same
  obtain ⟨μ, law, near⟩ := (enacts x).2.law (K := F) (nsq_ket _) answers
  obtain ⟨ν, printed, real⟩ := implements.same_law zero fun k => (bitsOf x).getD k false
  rw [← PMF.eq_of_tv_le_zero near, law.unique (printed.map _), Socket.answer]
  simpa only [(enacts x).1, ite_true, id] using real.map _

variable [Enc.Injective O] {ι : Type} {input : ι → I} {K : ι → PMF (Option O)}

/-- CONSISTENCY of `Printed.running` with `RunQ`: the circuit that is called answers as the given quantum algorithm. -/
theorem running.hasLaw_of_runQ [DecidableEq 𝓢₀.W] [Fintype 𝓢₀.W]
    (asked : ∀ x C, (R x).party.Asked ⊤ C → ok C) (universal : applying ok 𝓢₀ 𝓢) (h : running R 𝓢 𝓢') {g f : Code}
    (given : QPTBy g f input K) {i} (run : RunQ g f (input i) (R (input i))) :
    (𝓢'.answer reading (input i)).HasLaw (ket 𝓢'.zero) (K i) := by
  choose F answers using universal.exists_law
  rw [← run.call_eq (β := fun _ => Option O) given (F := F) fun C writes wf => ?_]
  · exact h.hasLaw answers _
  obtain ⟨t₁, t₂, first, -, e⟩ := run
  refine (answers C).unique (universal.hasLaw (asked (input i) C ?_) wf)
  rw [e, Process.party_bind, first.party_eq writes]
  exact .inl rfl

/-- The same with `Code.Draw`, for a classical probabilistic algorithm. -/
theorem running.hasLaw_of_draw (universal : applying ok 𝓢₀ 𝓢) (h : running R 𝓢 𝓢') {P : Code}
    (given : P.Samples input K) {i} (run : P.Draw (input i) (R (input i))) :
    (𝓢'.answer reading (input i)).HasLaw (ket 𝓢'.zero) (K i) := by
  choose F answers using universal.exists_law
  rw [← run.call_eq (β := fun _ => Option O) given F]
  exact h.hasLaw answers _

end QL

/-! ## The unitary implementation has the law of the algorithm (P03, proof of Lemma 18.8)
This holds for every plan that the clause `Universal.Implements` admits. -/

namespace QL.Universal

open Crypto Quantum Ket Consistency
open scoped ENNReal

variable {a o n : ℕ} {Y : Type} {𝓢 : Given a o} [Fintype 𝓢.W] [DecidableEq 𝓢.W]

/-! ### One job -/

/-- CONSISTENCY of `Job.Runs`: what is read off the qubits after the job has the law of the circuit. -/
theorem Job.Runs.hasLaw {J : Job a o n} {out : List Bool → Y} {R : Trial Y} (h : J.Runs 𝓢 out R) :
    nsq (J.final 𝓢 (ket 𝓢.zero)) = 1 ∧ R.HasLaw
      ((@born _ _ ⟨(fun _ => false, fun _ => 𝓢.zero)⟩ (J.final 𝓢 (ket 𝓢.zero))).map fun p => out (J.bits p.1)) := by
  obtain ⟨unitary, lay, compiles, reads⟩ := h
  let _ : Inhabited (Block 𝓢 n) := ⟨(fun _ => false, fun _ => 𝓢.zero)⟩
  have one : nsq (J.final 𝓢 (ket 𝓢.zero)) = 1 := List.foldlRecOn (motive := (nsq · = 1)) _ _ (by simp)
    fun ψ e g hg => .trans (by simpa only [finsum_eq_sum_of_fintype, nsq] using unitary g hg ψ) e
  obtain ⟨F, z, mem, inj, placed, state⟩ := @exists_places _ _ _ _ (_) _ _ _ _ _ _ _ _ _
    (Op.isLinear_run 𝓢) _ compiles () () _ rfl
  replace state : J.final 𝓢 (ket 𝓢.zero) = ∑ t ∈ F, R.amp t • Amp.ket (z t) := by
    simp only [← Amp.ket_eq] at state
    rw [Job.final, tensorOfFamily_single, tensorOfTwo_single]
    exact (congrArg (J.ops.foldl _) (Amp.ket_eq _).symm).trans state
  refine ⟨one, .of_tsum fun f => ?_⟩
  have prob p : born (J.final 𝓢 (ket 𝓢.zero)) p = .ofReal (‖J.final 𝓢 (ket 𝓢.zero) p‖ ^ 2) :=
    (PMF.ofReal_real _ p).symm.trans (congrArg _ (born_real one p))
  rw [PMF.tsum_map_mul]
  simp only [prob]
  rw [state]
  exact Amp.tsum_sum_ket (f := fun p => f (out (J.bits p.1))) inj (fun t => (mem t).2) fun t ht =>
    congrArg f (reads t _ (placed t ht))

variable (𝓢) in
/-- The probability that `b` is read after the job. -/
private noncomputable def Job.chance (J : Job a o n) (b : List Bool) : ℝ≥0∞ :=
  ∑ p with J.bits p.1 = b, ‖J.final 𝓢 (ket 𝓢.zero) p‖ₑ ^ 2

private theorem Job.tsum_chance (J : Job a o n) (g : List Bool → ℝ≥0∞) :
    ∑' b, J.chance 𝓢 b * g b = ∑ p, ‖J.final 𝓢 (ket 𝓢.zero) p‖ₑ ^ 2 * g (J.bits p.1) := by
  simp only [chance, Finset.sum_filter, Finset.sum_mul]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  exact Finset.sum_congr rfl fun p _ => (tsum_eq_single (J.bits p.1) fun b ne => by simp [ne.symm]).trans (by simp)

/-- The laws of the circuits that the script runs. -/
@[expose] def _root_.QL.Script.laws (s : Script Y) : Laws s.S := fun q => {μ | (s.circuit q).HasLaw μ}

private theorem Job.Runs.tsum_chance_le {s : Script Y} {q} {J : Job a o n} {out : List Bool → s.S.Answer q}
    (h : J.Runs 𝓢 out (s.circuit q)) (g) : ∑' b, J.chance 𝓢 b * g (out b) ≤ s.laws.fn 0 q g := by
  obtain ⟨one, law⟩ := h.hasLaw
  refine le_trans (le_of_eq ?_) (le_add_self.trans (Laws.le_fn (L := s.laws) law))
  rw [J.tsum_chance fun b => g (out b), PMF.tsum_map_mul, tsum_fintype]
  simp [born, one, ENNReal.ofReal_pow]

/-! ### The jobs one after the other -/

variable {next : List (List Bool) → Y ⊕ Job a o n} {marks : List (List Bool) → List BinaryTree} {f : Y → ℝ≥0∞}

variable (next) in
/-- After the outcomes `u`, `next` asks for the jobs of the list, which have the outcomes of the list. -/
private def Chain : List (List Bool) → List (Job a o n × List Bool) → Prop
  | _, [] => True
  | u, e :: l => (next u = .inr e.1 ∧ e.2.length = min e.1.w n) ∧ Chain (u ++ [e.2]) l

private theorem chain_append {u l l'} :
    Chain next u (l ++ l') ↔ Chain next u l ∧ Chain next (u ++ l.map Prod.snd) l' := by
  induction l generalizing u with
  | nil => simp [Chain]
  | cons e l ih => simp [Chain, ih, and_assoc]

variable (𝓢) in
/-- The probability of the outcomes. -/
private noncomputable def weight (l : List (Job a o n × List Bool)) : ℝ≥0∞ := (l.map fun e => e.1.chance 𝓢 e.2).prod

variable (𝓢 next f) in
/-- The expectation of `f` at the output, after the outcomes `u`. -/
private noncomputable def future (u : List (List Bool)) : ℝ≥0∞ :=
  total (weight 𝓢) (fun l y => Chain next u l ∧ next (u ++ l.map Prod.snd) = .inl y) f

private theorem le_future_of_halts {u y} (halts : next u = .inl y) : f y ≤ future 𝓢 next f u :=
  le_trans (by simp [Chain, halts, weight]) (ENNReal.le_tsum ([], y))

private theorem le_future_of_asks {u J} (asks : next u = .inr J) :
    ∑' b, J.chance 𝓢 b * future 𝓢 next f (u ++ [b]) ≤ future 𝓢 next f u := by
  simp only [future, total, ← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod]
  refine le_trans (ENNReal.tsum_le_tsum fun ⟨b, l, y⟩ => ?_) (ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun p : List Bool × List (Job a o n × List Bool) × Y => ((J, p.1) :: p.2.1, p.2.2))
    (fun _ _ e => by simpa [Prod.ext_iff, and_assoc] using e) _)
  by_cases never : J.chance 𝓢 b = 0
  · simp [never]
  obtain ⟨p, read, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero never
  have length : b.length = min J.w n := by simp [← (Finset.mem_filter.1 read).2, Job.bits]
  rw [ENNReal.mul_iSup]
  exact iSup_le fun ⟨rest, halts⟩ => le_iSup_of_le ⟨⟨⟨asks, length⟩, rest⟩, by simpa using halts⟩
    (by simp [weight, mul_assoc])

variable (𝓢 next) in
/-- A point is the list of the jobs so far, with their outcomes. -/
private noncomputable def ledger : Ledger ((Job a o n × List Bool) ⊕ BinaryTree) (List (Job a o n × List Bool)) where
  Seen es := Chain next [] (es.filterMap Sum.getLeft?)
  point es := es.filterMap Sum.getLeft?
  weight := weight 𝓢
  earlier _ _ seen := (chain_append.1 (List.filterMap_append ▸ seen)).1
  finite l := by
    induction l with
    | nil => simp [weight]
    | cons e l ih => exact ENNReal.mul_ne_top (by simp [Job.chance]) ih
  fades _ _ zero := by simp_all [weight]

private theorem weighs_call {s : Script Y} {out} (q) :
    (ledger 𝓢 next).Weighs ((seen 𝓢 s out).call q) (s.laws.fn 0 q) := fun u g => by
  have shape {v y} (h : (ledger 𝓢 next).Leads ((seen 𝓢 s out).call q) u v y) : ∃ J b, next (u.map Prod.snd) = .inr J ∧
      J.Runs 𝓢 (out q) (s.circuit q) ∧ v = u ++ [(J, b)] ∧ y = out q b := by
    obtain ⟨past, _, chain, rfl, rfl, ⟨-, ⟨⟩⟩ | ⟨J, b, rfl, runs, read⟩⟩ := h
    have point : (past ++ [Sum.inl (J, b)]).filterMap Sum.getLeft? = past.filterMap Sum.getLeft? ++ [(J, b)] := by simp
    exact ⟨J, b, (chain_append.1 ((congrArg (Chain next []) point).mp chain)).2.1.1, runs, point, read _ rfl⟩
  by_cases reached : ∃ v y, (ledger 𝓢 next).Leads ((seen 𝓢 s out).call q) u v y
  swap
  · exact le_trans (le_of_eq (ENNReal.tsum_eq_zero.2 fun p => ENNReal.iSup_eq_zero.2 fun h => (reached ⟨_, _, h⟩).elim))
      zero_le
  obtain ⟨_, _, leads⟩ := reached
  obtain ⟨J, -, asks, runs, -⟩ := shape leads
  refine le_trans ?_ (mul_le_mul_right (runs.tsum_chance_le g) _)
  refine (tsum_le_of_cover (fun b => (u ++ [(J, b)], out q b)) fun ⟨v, y⟩ => ?_).trans_eq ENNReal.tsum_mul_left
  by_cases leads : (ledger 𝓢 next).Leads ((seen 𝓢 s out).call q) u v y
  · obtain ⟨_, b, asks', -, rfl, rfl⟩ := shape leads
    obtain rfl := Sum.inr.inj (asks'.symm.trans asks)
    exact .inr ⟨b, rfl, by simp [ledger, weight, mul_assoc]⟩
  · simp [leads]

private theorem weighs_note {s : Script Y} {out} (v) : (ledger 𝓢 next).Weighs ((seen 𝓢 s out).note v) (· ()) :=
  fun u g => total_le_of_eq fun _ _ ⟨_, _, _, start, point, shown⟩ => by
    obtain ⟨-, ⟨⟩⟩ | rfl := shown
    exact ⟨point.symm.trans (.trans (by simp [ledger]) start), rfl⟩

/-- The jobs one after the other have at most the expectations of the text. -/
private theorem Plays.future_le {s : Script Y} (plays : Plays 𝓢 next marks s) :
    future 𝓢 next f [] ≤ s.text.wp (s.laws.fn 0) 0 f := by
  obtain ⟨out, plays⟩ := plays
  refine le_trans (total_mono ?_) ((Ledger.Weighs.shown (Λ := ledger 𝓢 next) (D := seen 𝓢 s out) weighs_call
    weighs_note s.text [] f).trans_eq (one_mul _))
  rintro l y ⟨chain, halts⟩
  have asked i (hi : i < l.length) :
      next ((l.map Prod.snd).take i) = .inr l[i].1 ∧ l[i].2.length = min l[i].1.w n := by
    rw [← List.take_append_drop i l, List.drop_eq_getElem_cons hi] at chain
    simpa using (chain_append.1 chain).2.1
  obtain ⟨es, shown, rfl, -⟩ := plays l y asked halts
  exact ⟨[], es, chain, rfl, rfl, shown⟩

/-! ### The law of the output -/

variable {m : ℕ} {σ : ℕ → Option Copy}

/-- CONSISTENCY of `Obeys` and `Plays` (P03, proof of Lemma 18.8: «the distribution of the output does not change»): the
law of the output of the circuit is a law of the text, whose calls have the laws of their circuits. -/
theorem Plan.Obeys.below (unitary : ∀ second x, IsUnitary (dir 𝓢 second false x)) {P : Plan 𝓢 Y n m}
    (obeys : P.Obeys next marks σ) {s : Script Y} (plays : Plays 𝓢 next marks s) {ν}
    (law : (P.caller σ).HasLaw (ket 𝓢.zero) ν) : s.text.Below s.laws ν := fun f => by
  refine (obeys.tsum_mul_le (nsq_ket _) unitary (G := future 𝓢 next f) (fun u => ?_) law).trans plays.future_le
  rcases asks : next u with y | J
  · exact le_future_of_halts asks
  · exact (J.tsum_chance fun b => future 𝓢 next f (u ++ [b])).ge.trans (le_future_of_asks asks)

/-- CONSISTENCY of `Universal.Implements`: what is read off the output register after a run on `code x` has a law of the
algorithm; so it has the law of the algorithm if there is only one (`Alg.Below.eq_of_dist`). -/
theorem Implements.below (unitary : ∀ second x, IsUnitary (dir 𝓢 second false x)) {X : Type} {Y : X → Type}
    {code : X → List Bool} {read : ∀ x, List Bool → Y x} {a' o' : ℕ}
    {A : ∀ x, Given a o → Script (Y x) → Prop} {𝓢' : Socket a' o'} {any copies}
    (h : Implements code read A 𝓢 𝓢' any copies) (x : X) : ∃ s ν, A x 𝓢 s ∧ s.text.Below s.laws ν ∧
      (((𝓢'.run fun k => (code x).getD k false).trial 𝓢'.zero).map fun y => read x (.ofFn y)).HasLaw ν := by
  obtain ⟨n, l, plan, write, start, -, plays, reads, zero, implements⟩ := h
  obtain ⟨next, marks, obeys, plays⟩ := plays x
  obtain ⟨s, printed, plays⟩ := plays 𝓢 (.inl rfl)
  obtain ⟨_, _, -⟩ := id implements
  obtain ⟨μ, planned, run⟩ := implements.same_law zero x
  refine ⟨s, _, printed, obeys.below unitary plays ?_, run.trial.map _⟩
  exact (congrArg (fun out => Caller.HasLaw ⟨_, _, out⟩ (ket 𝓢.zero) _) (funext fun _ => reads x _)).mp
    (planned.map fun y => read x (.ofFn y))

/-- The circuits for which `HFast.exists_rounds` gives an implementation meet the hypotheses. -/
theorem exists_isUnitary_dir_given {𝓑 : Plug} (good : 𝓑.Good a o) (k : Bool) :
    ∃ (_ : Fintype (given a o 𝓑 k).W) (_ : DecidableEq (given a o 𝓑 k).W),
      ∀ second x, IsUnitary (dir (given a o 𝓑 k) second false x) :=
  ⟨_, _, isUnitary_dir_sock (β := Plug.inner good k) (k := k) (fun _ => rfl)
    (by cases k; exacts [rfl, seconds_inner good true])⟩

/-- CONSISTENCY of `OnFixed`: copies that act on a fresh register each, the exchanges being left out, are refused. -/
example : ¬OnFixed (G := Crypto.Gate) (w := 0) (r := 2) [.call false [] [] 0, .call true [] [] 1] := fun ⟨_, fixed⟩ =>
  nomatch (fixed _ _ _ 0 (.head _)).trans (fixed _ _ _ 1 (.tail _ (.head _))).symm

/-- CONSISTENCY of `applyAll`: without a kind of gates, a round moves basis states only. -/
example {m n : ℕ} {O H : Type} (K : Fin 0 → Kind m) (w : ∀ i, (K i).Wires n) (p q) :
    (applyAll (O := O) (H := H) K w 0).mat p q = 0 ∨ (applyAll (O := O) (H := H) K w 0).mat p q = 1 := by
  classical
  simp only [applyAll, Staged.mat_beside, Staged.mat_map, Matrix.kroneckerMap_apply, Crypto.funMatrix_apply,
    Matrix.one_apply]
  split_ifs <;> simp

end QL.Universal
