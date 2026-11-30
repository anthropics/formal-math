/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P03
public import PaperDefs.Common.Circuits
public import PaperDetails.Common.Letters
public import QLStatement.Base.Machine.Run
public import QLStatement.Base.Math.Measure
public import QLStatement.Base.Model.Quantum
import QL.P03.Limits.Timed
import QL.Prob.Distance.Rules
import QL.Close.Short.ToPoly
import QL.Prob.Pmf.Bits
public import QL.Ket.State.Weight
public import QLStatement.Base.Model.Lawful
public import PaperDetails.Common.Code

/-! # Paper 3, Proposition 13.2: the minimal statements follow from the bounds for the calls -/

public section

namespace QL.P03

open QL.Common Crypto Crypto.Quantum Matrix Real Ket Limits
open scoped Matrix.Norms.L2Operator

/-- The algorithm as in the end theorems. -/
private def OracleAlgorithm.algorithm {Y : Type} (A : OracleAlgorithm Y) : Algorithm Y :=
  ⟨A.program, A.input, A.told, A.width, A.length, A.output⟩

/-! ## Circuits with copies of the rotation -/

/-- The output has the law of a measurement at the end of the gates. -/
private theorem exists_law_eq_born {G : Type} [Gates G] (C : QuantumCircuit G) (wf : C.WellFormed) (φ : C.Advice) (x) :
    ∃ ψ, nsq ψ = 1 ∧ ∀ [Gates.Matrices G] [Gates.Lawful G], C.lawFrom φ x =
      (born (C.gates.foldl (fun ψ g => g.operator *ᵥ ψ) ψ)).map fun z => (C.registers.symm z).2.1 := by
  let place (u : BitVec C.otherQubits) := C.join (.ofFn x) [] u
  have blank (u) : place u = C.registers (x, fun _ => false, u) := by
    have (k : ℕ) : (List.replicate C.outputQubits false).getD k false = false := by grind
    simp only [place, QuantumCircuit.registers, Equiv.ofBijective_apply, QuantumCircuit.join, List.ofFn_const, this,
      List.getD_nil]
  have injective : place.Injective := fun u v e => by simpa [blank] using e
  have start : ∑ u, Pi.single (place u) (φ.1 u) = funMatrix place *ᵥ φ.1 := by
    ext z
    simp [funMatrix, mulVec, dotProduct, Pi.single_apply]
  have normed := (nsq_mulVec_of_isometry _ (funMatrix_isometry injective) φ.1).trans φ.2
  refine ⟨_, normed, fun [_] [_] => PMF.ext_real fun y => ?_⟩
  have final := (nsq_mulVec_of_isometry _ (circuitOp_isUnitary C.gates) _).trans normed
  rw [QuantumCircuit.lawFrom_real wf, (wf.deferred φ x).2.1, start, foldl_op_mulVec, ← PMF.pr_singleton, PMF.pr_map,
    pr_born final, Finset.sum_comm]
  classical simp [Ket.weight, Finset.sum_filter, ← C.registers.sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm (β := ℝ) (s := .univ (α := Fin C.outputQubits → Bool))]
  rfl

variable {𝒢 : GateSet} {n p w : ℕ} {x : Fin n → ℤ} {ε : ℝ}

/-- A gate or a copy as a step of the end theorems. -/
private def step : Placed w (GateOrCopy 𝒢 (n * p)) → Step 𝒢.Gate n p w
  | ⟨.inl g, q, distinct⟩ => .inl ⟨g, q, distinct⟩
  | ⟨.inr (inverse, c), q, _⟩ => .inr (inverse, .ofFn fun j : Fin c => q (j.natAdd _), fun j => q (j.castAdd c))

private theorem step_wf : ∀ g : Placed w (GateOrCopy 𝒢 (n * p)), (step g).WF
  | ⟨.inl _, _, _⟩ => trivial
  | ⟨.inr (_, c), q, distinct⟩ => ⟨distinct.comp (Fin.castAdd_injective ..), fun j mem => by
    obtain ⟨i, same⟩ := List.mem_ofFn.1 mem
    have := congrArg Fin.val (distinct same)
    simp at this
    omega⟩

private theorem controlledRotation_eq : controlledRotation p x ε = (rotation p x ε).submatrix point point := by
  ext u v
  have last (z : BitVec (n * p + 1)) : z.msb = (point z).2 := by simp [point, BitVec.msb_eq_getLsbD_last]
  simp only [controlledRotation, last]
  rfl

/-- An operator with controls, on some qubits among others. -/
private theorem onQubits_controlled {k c : ℕ} (M : Matrix (BitVec k) (BitVec k) ℂ) {q : Fin (k + c) → Fin w}
    (distinct : q.Injective) (u v : BitVec w) :
    onQubits (of fun u v => if ∀ j : Fin c, v[j.natAdd k] then onQubits M (Fin.castAdd c) u v
      else if u = v then 1 else 0) q u v =
    if ∀ j : Fin c, v[q (j.natAdd k)] then onQubits M (fun j => q (j.castAdd c)) u v else if u = v then 1 else 0 := by
  have picked : (∀ j : Fin c, (pick q v)[j.natAdd k]) ↔ ∀ j : Fin c, v[q (j.natAdd k)] :=
    forall_congr' fun j => by rw [Fin.getElem_fin, getElem_pick q v (j.natAdd k), Fin.getElem_fin]
  by_cases controls : ∀ j : Fin c, v[q (j.natAdd k)]
  · refine .trans ?_ ((congrFun₂ (onQubits_onQubits distinct M) u v).trans (ite_eq_left controls).symm)
    simp only [onQubits, of_apply, ite_eq_left (picked.2 controls)]
  · refine .trans ?_ ((congrFun₂ (onQubits_one q) u v).trans (ite_eq_right controls).symm)
    simp only [onQubits, of_apply, ite_eq_right (mt picked.1 controls), one_apply]

private theorem op_eq : ∀ g : Placed w (GateOrCopy 𝒢 (n * p)),
    @Placed.operator _ _ _ (GateOrCopy.matrices (controlledRotation p x ε)) g = (step g).mat (rotation p x ε)
  | ⟨.inl _, _, _⟩ => rfl
  | ⟨.inr (inverse, c), q, distinct⟩ => by
    have operator : (bif inverse then (controlledRotation p x ε)ᴴ else controlledRotation p x ε) =
        (bif inverse then (rotation p x ε)ᴴ else rotation p x ε).submatrix point point := by
      rw [controlledRotation_eq]
      cases inverse <;> rfl
    ext u v
    simp only [step, Step.mat, of_apply, List.forall_mem_ofFn_iff, ← operator]
    exact onQubits_controlled _ distinct u v

private theorem lawful (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 4) :
    @Gates.Lawful (GateOrCopy 𝒢 (n * p)) _ (GateOrCopy.matrices (controlledRotation p x ε)) := by
  let _ := GateOrCopy.matrices (𝒢 := 𝒢) (controlledRotation p x ε)
  have alone (g : GateOrCopy 𝒢 (n * p)) :
      Gates.Matrices.mat g = (step ⟨g, id, Function.injective_id⟩).mat (rotation p x ε) :=
    (onQubits_id _).symm.trans (op_eq ⟨g, id, Function.injective_id⟩)
  refine ⟨fun g => mem_unitaryGroup_iff'.2 (alone g ▸ ((step_wf _).mat_rotation h0 h1).1),
    fun g j u v control ne => ?_⟩
  refine ((step_wf _).mat_rotation h0 h1).2.1 j ?_ u v (alone g ▸ ne)
  rcases g with g | ⟨inverse, c⟩
  · rintro ⟨i, free, rfl⟩
    exact Bool.false_ne_true (free.symm.trans control)
  · rintro rfl
    exact of_decide_eq_true control rfl

private theorem tv_law_le (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 4) {C : QuantumCircuit (GateOrCopy 𝒢 (n * p))}
    (wf : C.WellFormed) (φ y) :
    (@QuantumCircuit.lawFrom _ _ C (GateOrCopy.matrices (controlledRotation p x 0)) φ y).totalVariation
      (@QuantumCircuit.lawFrom _ _ C (GateOrCopy.matrices (controlledRotation p x ε)) φ y) ≤
      C.gates.countP (·.gate.isRight) * (π / 2 * ε) := by
  obtain ⟨ψ, normed, law⟩ := exists_law_eq_born C wf φ y
  rw [@law (_) (lawful (x := x) h0 h1), @law (_) (lawful (x := x) le_rfl (by norm_num))]
  simp only [op_eq]
  refine (PMF.tv_map_le ..).trans (tv_born_foldl_le
    (fun g _ => ((step_wf g).mat_rotation le_rfl (by norm_num)).1) (fun g _ => ((step_wf g).mat_rotation h0 h1).1)
    (fun g _ => ((step_wf g).mat_rotation h0 h1).2.2.trans_eq ?_) normed)
  obtain ⟨_ | _, _, _⟩ := g <;> rfl

instance {k : ℕ} : Enc.Injective (GateOrCopy 𝒢 k) := inferInstanceAs (Enc.Injective (Fin 𝒢.card ⊕ Bool × ℕ))

/-! ## The two parts -/

open _root_.Classical in
theorem proposition_13_2a : Proposition_13_2a := by
  intro 𝒢 _ n p Q x ε advice Y A μ ν outcomes fewCopies _ _ _ h0 h1 hμ hν
  have : Nonempty (QuantumCircuit (GateOrCopy 𝒢 (n * p))) := ⟨⟨0, 0, 0, []⟩⟩
  let price (C : QuantumCircuit (GateOrCopy 𝒢 (n * p))) : ℕ :=
    if C.WellFormed then C.gates.countP (·.gate.isRight) else ⌈(π / 2 * ε)⁻¹⌉₊
  have each (C) : (outcomes 0 C).totalVariation (outcomes ε C) ≤ price C * (π / 2 * ε) := by
    unfold price
    split_ifs with wf
    · exact (PMF.tv_map_le ..).trans (tv_law_le h0 h1 wf ..)
    obtain rfl | pos := h0.eq_or_lt
    · simp
    · exact (PMF.tv_le_one ..).trans ((inv_le_iff_one_le_mul₀ (by positivity)).1 (Nat.le_ceil _))
  have spent (l) (few : fewCopies l) : (l.map price).sum ≤ Q :=
    (congrArg List.sum (List.map_congr_left fun C hC => ite_eq_left (few.1 C hC))).trans_le few.2
  rw [PMF.tv_comm]
  calc ν.totalVariation μ ≤ Q * (π / 2 * ε) := Algorithm.Ends.tv_le_of_price (A := A.algorithm) ⟨inferInstance, hν⟩
        ⟨inferInstance, hμ⟩ (fun _ => rfl) (fun _ => rfl) spent (by positivity) each
    _ ≤ Q * (3.15 / 2 * ε) := by gcongr; exact pi_lt_d2.le
    _ ≤ _ := by linarith [mul_nonneg Q.cast_nonneg h0]

theorem proposition_13_2b : Proposition_13_2b := by
  intro n p Q x ε Y A μ ν answers hn hp hx h0 h1 hμ hν
  have law {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 4) (y : Fin n → ZMod (2 ^ p)) :
      (PMF.bernoulliReal (cosineAcceptance x ε y)).prob {true} = bias x ε y :=
    have ⟨lower, upper⟩ := abs_le.1 (abs_bias_le (x := x) h0 y)
    PMF.pr_bernoulliReal (x := bias x ε y) ⟨by linarith, by linarith⟩
  exact priceClassical n p Q x ε _ _ Y A.algorithm μ ν hn hp hx h0 h1 (law h0 h1) (law le_rfl (by norm_num))
    ⟨⟨fun _ => ⟨_, rfl⟩⟩, hμ⟩ ⟨⟨fun _ => ⟨_, rfl⟩⟩, hν⟩

/-! ## The hypotheses can be met -/

/-- Stateless oracles exist on words of every length, and a program that asks nothing ends. -/
private theorem exists_ends {I : Type} {O : I → Type} [Enc I] [Enc.Injective I] [∀ y, Enc (O y)]
    [∀ y, Enc.Injective (O y)] :
    ∃ (A : OracleAlgorithm (Option Unit)) (μ : PMF (Option Unit)),
      ∀ (𝒪 : RandomFunction I O) (E : List I → Prop), E [] →
      (∃ K : ∀ W, AnswerLaw W, ∀ W, Obeys (K W) 𝒪.spec) ∧ A.Ends 𝒪.spec E μ := by
  obtain ⟨s, maps⟩ := (Poly.const (Γ := told (fun _ : Unit => 0) fun _ => ()) ()).exists_returns
  have returns := (maps ()).2
  have asks (𝒪 : RandomFunction I O) {E : List I → Prop} (empty : E []) : s.oalg.Asks 0 () 𝒪.spec E :=
    fun κ input given K _ =>
    Tape.prob_eq_one_of_imp (returns.calls κ input given K fun _ _ => nofun) <| by
      rintro r ⟨_ | ⟨⟨⟩, _⟩, queries, -⟩
      exact ⟨[], List.forall₂_nil_right_iff.1 queries ▸ .nil, empty⟩
  have runs (𝒪 : RandomFunction I O) : s.oalg.Runs 0 () 𝒪.spec ⊤ ⊤ (· = .pure (some ())) :=
    ⟨returns.halts, inferInstance, asks 𝒪 (by simp), returns.output.mono (fun _ _ _ _ => nofun) fun _ => id⟩
  exact ⟨⟨_, _, _, _, _, _⟩, _, fun 𝒪 E empty => ⟨Classical.skolem.1 𝒪.exists_obeys,
    (Consistency.ends_of_runs (runs 𝒪) (asks 𝒪 empty) (gives_wordsOf ())).2⟩⟩

/-- Part (a), for every oracle that runs circuits -/
example (Q : ℕ) : ∃ (A : OracleAlgorithm (Option Unit)) (μ : PMF (Option Unit)),
    ∀ outcomes : RandomFunction (QuantumCircuit (GateOrCopy 𝒢 (n * p))) fun _ => List Bool,
      (∃ K : ∀ W, AnswerLaw W, ∀ W, Obeys (K W) outcomes.spec) ∧ A.Ends outcomes.spec
        (fun l => (∀ C ∈ l, C.WellFormed) ∧ (l.map fun C => C.gates.countP (·.gate.isRight)).sum ≤ Q) μ :=
  have ⟨A, μ, ends⟩ := exists_ends (O := fun _ => List Bool)
  ⟨A, μ, fun outcomes => ends outcomes _ (by simp)⟩

/-- Part (b), for every law of the answers -/
example (Q : ℕ) : ∃ (A : OracleAlgorithm (Option Unit)) (μ : PMF (Option Unit)),
    ∀ answer : (Fin n → ZMod (2 ^ p)) → PMF Bool,
      (∃ K : ∀ W, AnswerLaw W, ∀ W, Obeys (K W) (asOracle answer)) ∧ A.Ends (asOracle answer) (·.length ≤ Q) μ :=
  have ⟨A, μ, ends⟩ := exists_ends (O := fun _ => Bool)
  ⟨A, μ, fun answer => ends (fun y => (answer y).map some) _ Q.zero_le⟩

end QL.P03
