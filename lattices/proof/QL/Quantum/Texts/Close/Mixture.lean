/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Texts.Calls.Trusted
public import QL.Quantum.Density.Adversary

/-! # Mixed advice: a mixture of pure states, and its purification, in which no gate acts on the added qubits
(proof of P02 Lemma 19.4) -/

public section

namespace QL

open Crypto Common Matrix
open scoped Kronecker

section
open Quantum

variable {A : Type} [Fintype A] [DecidableEq A] (z : A) (φ : A → ℂ)

/-- The unit vector in the direction of `φ`, or the basis state `z`. -/
@[expose] noncomputable def Ket.direction : A → ℂ := if φ = 0 then ket z else ((√(nsq φ))⁻¹ : ℝ) • φ

theorem Ket.nsq_direction : nsq (direction z φ) = 1 := by
  rw [direction]
  split_ifs with e
  · exact nsq_ket _
  · rw [← Complex.coe_smul, nsq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (nsq_nonneg _), inv_mul_cancel₀ (nsq_eq_zero_iff.not.2 e)]

theorem Ket.smul_direction : (√(nsq φ) : ℂ) • direction z φ = φ := by
  rw [direction]
  split_ifs with e
  · simp [e, nsq]
  · have := (Real.sqrt_eq_zero (nsq_nonneg _)).not.2 (nsq_eq_zero_iff.not.2 e)
    rw [Complex.coe_smul, smul_smul, mul_inv_cancel₀ this, one_smul]

end

namespace HBox

open Quantum Ket

variable {a o : ℕ} (β : HBox a o) {H : Type} [Fintype H] [DecidableEq H] (z : H) {ψ : H → β.W → ℂ}
  (unit : ∑ k, nsq (ψ k) = 1)

/-- The box with the mixed advice `∑ |ψ k⟩⟨ψ k|`, which is purified: `k` is the content of added qubits. -/
@[expose] noncomputable def purify : HBox a o where
  W := β.W × H
  zero := (β.zero, z)
  V x := (β.V x ⊗ₖ (1 : Matrix H H ℂ)).submatrix (Equiv.prodAssoc ..).symm (Equiv.prodAssoc ..).symm
  unitary x := IsUnitary.submatrix ((β.unitary x).kronecker .one) _
  adv p := ψ p.2 p.1
  nsq_adv := (Fintype.sum_prod_type_right _).trans unit
  env := β.env

theorem dir_purify (b x y u k y' u' k') : (β.purify z unit).dir b x (y, u, k) (y', u', k') =
    if k = k' then β.dir b x (y, u) (y', u') else 0 := by
  cases b
  · exact (mul_ite ..).trans (if_congr .rfl (mul_one _) (mul_zero _))
  · refine (congrArg star ((mul_ite ..).trans (if_congr eq_comm (mul_one _) (mul_zero _)))).trans
      ((apply_ite ..).trans ?_)
    exact if_congr .rfl rfl (star_zero _)

theorem dir_purify_mulVec (b x) (φ : (Fin o → Bool) × β.W × H → ℂ) (y u k) :
    ((β.purify z unit).dir b x *ᵥ φ) (y, u, k) = (β.dir b x *ᵥ fun p => φ (p.1, p.2, k)) (y, u) := by
  refine (Fintype.sum_prod_type _).trans (.trans (Finset.sum_congr rfl fun y' _ => ?_) (Fintype.sum_prod_type _).symm)
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun u' _ => ?_)
  refine (Finset.sum_eq_single k (fun k' _ hk => ?_) (by simp)).trans ?_
  · exact mul_eq_zero_of_left ((dir_purify ..).trans (ite_eq_right hk.symm)) _
  · exact congrArg (· * _) ((dir_purify ..).trans (ite_eq_left rfl))

/-- No gate acts on the added qubits. -/
theorem act_purify {ι ρ : Type} [DecidableEq ι] [DecidableEq ρ] [mode : HMode] [Phase] (plain : ¬mode.allow)
    {D : HCirc ι ρ} (wf : D.WF a o) (Ψ : HAmp ι ρ (β.W × H)) (y v) : D.act (β.purify z unit) Ψ (y, v) =
      D.act β (fun p => Ψ (p.1, fun i => (p.2 i, (v i).2))) (y, fun i => (v i).1) := by
  suffices Pulls (D.act (β.purify z unit)) (fun p => (p.1, fun i => (p.2 i, (v i).2))) (D.act β) from
    congrFun (this Ψ) (y, fun i => (v i).1)
  refine HCirc.pulls_of_gates fun g hg χ => funext fun ⟨y', u⟩ => ?_
  have wf := HCirc.All.unroll wf g hg
  change g.act (β.purify z unit) χ _ = _
  cases g with
  | gate => rfl
  | zero => exact (plain wf).elim
  | swap => exact (plain wf.1).elim
  | call b ins outs r k =>
    obtain rfl : k = false := Bool.eq_false_iff.2 fun two => plain (wf.1 two).1
    have keep u' : (Function.update (fun i => (u i, (v i).2)) r (u', (v r).2)) =
        fun i => (Function.update u r u' i, (v i).2) := funext fun i => by
      by_cases e : i = r
      · subst e; simp
      · simp [e]
    rw [HGate.act_call, HGate.act_call]
    exact (dir_purify_mulVec ..).trans
      (congrArg (fun φ => (_ *ᵥ φ) _) (funext fun q => congrArg (fun s => χ (_, s)) (keep q.2)))

/-- The probabilities of the contents of the added qubits. -/
@[expose] noncomputable def weights {W : Type} [Fintype W] {ψ : H → W → ℂ} (unit : ∑ k, nsq (ψ k) = 1) : PMF H :=
  .ofFintype (fun k => .ofReal (nsq (ψ k))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => nsq_nonneg _, unit, ENNReal.ofReal_one])

/-- The box with the advice `φ`, normalized. -/
@[expose] noncomputable def along (φ : β.W → ℂ) : HBox a o :=
  { β with adv := direction β.zero φ, nsq_adv := nsq_direction .. }

/-- A run on one copy of a mixed advice is the mixture of the runs on the pure states. -/
theorem _root_.QL.HCirc.WF.law_purify {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [Unique ρ]
    [mode : HMode] [Phase] (plain : ¬mode.allow) {D : HCirc ι ρ} (wf : D.WF a o) (u : ι → Bool) :
    D.law (β.purify z unit) u = (weights unit).bind fun k => D.law (β.along (ψ k)) u := by
  let run k : HAmp ι ρ β.W := D.act β (tensorOfTwo (ket u) (tensorOfFamily fun _ => direction β.zero (ψ k)))
  have slice (y) (v : ρ → β.W) k : D.start (β.purify z unit) u (y, fun i => (v i, k)) =
      √(nsq (ψ k)) * run k (y, v) := by
    refine (β.act_purify z unit plain wf _ y _).trans (.trans ?_ (congrFun (map_smul (D.act β) _ _) _))
    refine congrArg (D.act β · _) (funext fun p => ?_)
    refine (tensorOfTwo_apply ..).trans (.trans (congrArg _ (tensorOfFamily_apply ..)) ?_)
    simp only [tensorOfTwo_apply, tensorOfFamily_apply, Fintype.prod_unique, Pi.smul_apply, smul_eq_mul]
    exact (congrArg _ (congrFun (smul_direction β.zero (ψ k)) _).symm).trans (mul_left_comm ..)
  have split : Function.Bijective fun (p : (ρ → β.W) × H) i => (p.1 i, p.2) :=
    ⟨fun p q e => Prod.ext (funext fun i => congrArg Prod.fst (congrFun e i))
      (congrArg Prod.snd (congrFun e default) :),
      fun v => ⟨(fun i => (v i).1, (v default).2), funext fun i => by rw [Subsingleton.elim default i]⟩⟩
  refine PMF.ext_real fun y => ?_
  refine (real_map_born_fst (wf.nsq_start ..) Function.injective_id y).trans ?_
  rw [← PMF.pr_singleton, PMF.pr_bind, PMF.expectation, tsum_fintype]
  refine (split.sum_comp _).symm.trans ((Fintype.sum_prod_type_right _).trans (Finset.sum_congr rfl fun k _ => ?_))
  have part : (D.law (β.along (ψ k)) u).prob {y} = ∑ v, ‖run k (y, v)‖ ^ 2 :=
    (PMF.pr_singleton ..).trans (real_map_born_fst (wf.nsq_start ..) Function.injective_id y)
  simp [part, slice, weights, PMF.real, nsq_nonneg, mul_pow, Finset.mul_sum]

/-- The same for a job with one register. -/
theorem _root_.QL.HJob.WF.law_purify [mode : HMode] [Phase] (plain : ¬mode.allow) {J : HJob} (wf : J.WF a o)
    (one : J.r = 1) : J.law (β.purify z unit) = (weights unit).bind fun k => J.law (β.along (ψ k)) := by
  obtain ⟨w, r, D⟩ := J
  obtain rfl : r = 1 := one
  simp only [HJob.law_eq, ← PMF.map_bind]
  exact congrArg _ (HCirc.WF.law_purify β z unit plain wf _)

/-- The same for one run of the box. -/
theorem law_purify (x) : (β.purify z unit).law x = (weights unit).bind fun k => (β.along (ψ k)).law x := by
  let _ := HMode.plain
  have wf : (HJob.once o (.ofFn x)).WF a o := by simpa using HJob.wf_once o (.ofFn x)
  refine PMF.ext fun y => ?_
  rw [← PMF.map_apply_of_injective _ List.ofFn_injective, ← PMF.map_apply_of_injective _ List.ofFn_injective y]
  simp only [PMF.map_bind, ← HJob.law_once, wf.law_purify β z unit id rfl]

end HBox

/-! ## Mixed advice as a mixture of pure states -/

/-- A box with mixed advice: the pure state in the direction of `ψ k` has the probability `nsq (ψ k)`. -/
structure HMix (a o : ℕ) : Type 1 where
  /-- the unitary operator; the advice of this box plays no part -/
  box : HBox a o
  /-- the names of the pure states; in the purification, the contents of the added qubits -/
  H : Type
  [fin : Fintype H]
  [dec : DecidableEq H]
  zero : H
  ψ : H → box.W → ℂ
  unit : ∑ k, Quantum.nsq (ψ k) = 1

attribute [instance] HMix.fin HMix.dec

section
open Quantum Ket

variable {a o : ℕ}

namespace HMix

variable (𝓜 : HMix a o)

/-- The purification. -/
@[expose] noncomputable def purify : HBox a o := 𝓜.box.purify 𝓜.zero 𝓜.unit

end HMix

end

namespace Common.QuantumCircuit

open Quantum Ket

variable {G : Type} [Gates G] {C : QuantumCircuit G}

/-- A purification: `σ.part k` is the vector on the qubits of `σ` that goes with the content `k` of the added qubits. -/
@[expose]
noncomputable def State.part (σ : C.State) (k h : BitVec C.otherQubits) : ℂ :=
  (Density.IsState.advice σ.2).ψ k (bitsEquiv _ h)

theorem State.sum_part (σ : C.State) (h h') : ∑ k, σ.part k h * star (σ.part k h') = σ.1 h h' :=
  congrFun₂ (Density.IsState.dens_advice σ.2) h h'

theorem State.sum_nsq_part (σ : C.State) : ∑ k, Quantum.nsq (σ.part k) = 1 :=
  .trans (Finset.sum_congr rfl fun k _ =>
    (bitsEquiv C.otherQubits).sum_comp fun u => ‖(Density.IsState.advice σ.2).ψ k u‖ ^ 2)
    (Density.IsState.advice σ.2).unit

private theorem re_mixed {K A : Type} [Fintype K] {χ : K → A → ℂ} (p) : (mixed χ p p).re = ∑ k, ‖χ k p‖ ^ 2 :=
  (Complex.re_sum ..).trans (Finset.sum_congr rfl fun _ _ => by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq])

private theorem foldl_mixed {K A : Type} [Fintype K] {χ : K → A → ℂ} [Fintype A] {S : Type} (U : S → Matrix A A ℂ)
    (l : List S) :
    l.foldl (fun ρ s => U s * ρ * (U s)ᴴ) (mixed χ) = mixed fun k => l.foldl (fun ψ s => U s *ᵥ ψ) (χ k) := by
  induction l generalizing χ with
  | nil => rfl
  | cons s l ih => rw [List.foldl_cons, ← mixed_mulVec, ih]; rfl

private theorem eq_mixed (σ : C.State) : σ.1 = mixed σ.part := Matrix.ext fun p q => (σ.sum_part p q).symm

open scoped ComplexOrder in
/-- The pure state `φ`. -/
@[expose] noncomputable def Advice.state (φ : C.Advice) : C.State :=
  ⟨vecMulVec φ.1 (star φ.1), posSemidef_vecMulVec_self_star _, by
  refine .trans ?_ (congrArg Complex.ofReal φ.2)
  rw [trace_vecMulVec, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ => (Complex.mul_conj' _).trans (by simp)⟩

private theorem state_eq_mixed (φ : C.Advice) : φ.state.1 = mixed fun _ : Unit => φ.1 :=
  Matrix.ext fun _ _ => (Fintype.sum_unique (fun _ : Unit => _)).symm

variable [Gates.Matrices G]

private theorem evolve_mixed {n : ℕ} (l : List (Placed n G ⊕ Fin n)) {K : Type} [Fintype K] (χ : K → BitVec n → ℂ) (z) :
    (evolve l (mixed χ) z z).re = ∑ k, ((branches l (χ k)).map fun ψ => ‖ψ z‖ ^ 2).sum := by
  induction l generalizing K with
  | nil => exact (re_mixed z).trans (by simp [branches])
  | cons s l ih =>
    rcases s with g | q
    · exact (congrArg (fun ρ => (evolve l ρ z z).re) (mixed_mulVec _).symm).trans (ih _)
    have e : QState.measured q false (mixed χ) + QState.measured q true (mixed χ) =
        mixed fun (p : K × Bool) u => if u[q] = p.2 then χ p.1 u else 0 := by
      ext u v
      cases hu : u[q.1] <;> cases hv : v[q.1] <;> simp [QState.measured, mixed, Fintype.sum_prod_type, hu, hv]
    refine (congrArg (fun ρ => (evolve l ρ z z).re) e).trans ((ih _).trans ?_)
    simp [branches, Fintype.sum_prod_type, add_comm]

private theorem probM_eq {σ : C.State} {K : Type} [Fintype K] {χ : K → BitVec C.otherQubits → ℂ}
    (e : σ.1 = mixed χ) (x y) :
    C.probWithState σ x y = ∑ k, ((branches C.steps (∑ u, Pi.single (C.join (.ofFn x) [] u) (χ k u))).map fun ψ =>
      ∑ u, ∑ x' : Fin C.inputQubits → Bool, ‖ψ (C.join (.ofFn x') (.ofFn y) u)‖ ^ 2).sum := by
  have start : ∑ k, ∑ k', single (C.join (.ofFn x) [] k) (C.join (.ofFn x) [] k') (σ.1 k k') =
      mixed fun k => ∑ u, Pi.single (C.join (.ofFn x) [] u) (χ k u) := by
    ext p q
    simp only [e, mixed, of_apply, Matrix.sum_apply, Finset.sum_apply, star_sum, Finset.sum_mul_sum, single_apply,
      Pi.single_apply]
    refine .trans (Finset.sum_congr rfl fun u _ => .trans (Finset.sum_congr rfl fun u' _ => ?_) Finset.sum_comm)
      Finset.sum_comm
    by_cases h₁ : p = C.join (.ofFn x) [] u <;> by_cases h₂ : q = C.join (.ofFn x) [] u' <;> simp [h₁, h₂, eq_comm]
  simp only [probWithState, start, evolve_mixed, List.sum_map_finsetSum]
  exact .trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm) Finset.sum_comm

/-- Each register starts in one of the components of the advice. -/
theorem template_probM_eq {G' : Type} [Gates G'] [Gates.Matrices G'] {σ : C.State} {K : Type} [Fintype K]
    {χ : K → BitVec C.otherQubits → ℂ} (e : σ.1 = mixed χ) (T : Template G') (y) :
    T.probWithState C σ y = ∑ κ : Fin T.registerCount → K, ∑ u, ‖T.steps.foldl (fun ψ s => s.matrix C *ᵥ ψ)
      (fun p => if p.1 = 0 then ∏ k, χ (κ k) (p.2 k) else 0) (y, u)‖ ^ 2 := by
  have start :
      (Matrix.of fun p q : BitVec T.qubits × (Fin T.registerCount → BitVec C.otherQubits) => if p.1 = 0 ∧ q.1 = 0 then
        ∏ k, σ.1 (p.2 k) (q.2 k)
        else 0) =
      mixed fun (κ : Fin T.registerCount → K) p => if p.1 = 0 then ∏ k, χ (κ k) (p.2 k) else 0 := by
    ext p q
    by_cases h₁ : p.1 = 0#T.qubits <;> by_cases h₂ : q.1 = 0#T.qubits <;>
      simp [e, mixed, h₁, h₂, Finset.prod_univ_sum, Finset.prod_mul_distrib]
  simp only [Template.probWithState, start, foldl_mixed, re_mixed]
  exact Finset.sum_comm

variable [Gates.Lawful G]

/-- `𝒟°` with a purification of `σ` as a box. -/
@[expose] noncomputable def boxM (C : QuantumCircuit G) (h : C.WellFormed) (σ : C.State) (E : HEnv := .trivial) :
    HBox C.inputQubits C.outputQubits :=
  (C.box h C.blank E).purify 0 σ.sum_nsq_part

/-- `𝒟°` with the advice `σ` as a mixture of pure states; `C.boxM h σ E` is its purification. -/
@[expose] noncomputable def mixture (C : QuantumCircuit G) (h : C.WellFormed) (σ : C.State) (E : HEnv := .trivial) :
    HMix C.inputQubits C.outputQubits :=
  ⟨C.box h C.blank E, _, 0, σ.part, σ.sum_nsq_part⟩

section
variable (h : C.WellFormed) {σ : C.State} {K : Type} [Fintype K] [DecidableEq K] (z : K)
  {χ : K → BitVec C.otherQubits → ℂ} (unit : ∑ k, nsq (χ k) = 1) (e : σ.1 = mixed χ)
include e

private theorem real_purify (x y) : (((C.box h C.blank).purify z unit).law x).real y = C.probWithState σ x y := by
  let β := (C.box h C.blank).purify z unit
  rw [probM_eq e]
  refine (real_map_born_fst (β.nsq_run x) Function.injective_id y).trans
    ((Fintype.sum_prod_type_right _).trans (Finset.sum_congr rfl fun k _ => ?_))
  refine .trans (Finset.sum_congr rfl fun u _ => congrArg (‖·‖ ^ 2) ?_) (h.nsq_box C.blank (χ k) x y)
  exact HBox.dir_purify_mulVec _ _ unit false ..

/-- Every purification of the advice gives the law of the runs. -/
theorem law_purify (x) (E : HEnv := .trivial) : ((C.box h C.blank E).purify z unit).law x = C.lawWithState σ x :=
  PMF.eq_dite_ofFintype (real_purify h z unit e x) _

end

theorem law_boxM (h : C.WellFormed) (σ : C.State) (x) (E : HEnv := .trivial) :
    (C.boxM h σ E).law x = C.lawWithState σ x :=
  law_purify h 0 σ.sum_nsq_part (eq_mixed σ) x E

theorem lawWithState_real (h : C.WellFormed) (σ : C.State) (x y) :
    (C.lawWithState σ x).real y = C.probWithState σ x y :=
  law_boxM h σ x ▸ real_purify h 0 σ.sum_nsq_part (eq_mixed σ) x y

/-- The gates are applied to the components of the advice, and the output register is measured. -/
theorem WellFormed.yields_lawM (h : C.WellFormed) {σ : C.State} {K : Type} [Fintype K]
    {χ : K → BitVec C.otherQubits → ℂ} (e : σ.1 = mixed χ) (x) :
    Yields (fun k =>
      circuitOperator C.gates *ᵥ funMatrix (C.join (.ofFn x) (.ofFn fun _ : Fin C.outputQubits => false)) *ᵥ χ k)
      (fun z i => z[Hole.wires C.inputQubits C.outputQubits C.otherQubits (.inr (.inl i))]) (C.lawWithState σ x) := by
  let lay (p : (Fin C.outputQubits → Bool) × BitVec C.otherQubits) := C.join (.ofFn x) (.ofFn p.1) p.2
  let V := (circuitOperator C.gates).submatrix lay lay
  have hV : IsUnitary V := h.isUnitary x
  have inj : lay.Injective := join_injective x
  have through := (Intertwines.of_isometry inj inj (circuitOp_isUnitary C.gates) hV fun _ _ => rfl).mulVec
  have unit : ∑ k, nsq (V *ᵥ tensorOfTwo (ket fun _ => false) (χ k)) = 1 := by
    simp only [nsq_mulVec_of_isometry _ hV, nsq_tensorOfTwo, nsq_ket, one_mul]
    exact_mod_cast trace_mixed.symm.trans (e ▸ σ.2.2)
  obtain ⟨μ, hμ⟩ := Yields.exists_law unit Prod.fst
  obtain rfl : C.lawWithState σ x = μ := PMF.ext_real fun y => by
    rw [lawWithState_real h, probM_eq e, ← PMF.pr_singleton, ← hμ]
    exact Finset.sum_congr rfl fun k _ => (h.nsq_box C.blank (χ k) x y).symm.trans (weight_fst ..).symm
  refine .of_eq ((Yields.funMatrix inj).2 (hμ.congr fun _ p _ => funext fun i => ?_)) fun k => ?_
  · exact (join_wires x p.1 p.2 (.inr (.inl i))).symm
  · rw [← through, ket_tensorOfTwo, mulVec_mulVec (M := funMatrix lay), funMatrix_mul]

theorem orc_boxM (h : C.WellFormed) {E : HEnv} (σ : C.State) (I : Type) (O : I → Type) [Enc I] [∀ x, Enc (O x)] :
    (C.boxM h σ E).orc I O = C.solverWithState σ :=
  funext fun x => by rw [HBox.orc, law_boxM (E := E)]; rfl

theorem test_boxM (h : C.WellFormed) {E : HEnv} (σ : C.State) (I : Type) [Enc I] :
    (C.boxM h σ E).test I = C.deciderWithState σ := funext fun x => by rw [HBox.test, law_boxM (E := E)]; rfl

section
variable {G' : Type} [Gates G'] [Gates.Matrices G'] [Spelling G'] {E : HEnv} [Spelling.Sound G' E]

/-- The state after the steps of `T`, which do not act on the added qubits. -/
private noncomputable def joint (E : HEnv) (h : C.WellFormed) (σ : C.State) (T : Template G') :
    HAmp (Fin T.qubits) (Fin T.registerCount) (BitVec C.otherQubits × BitVec C.otherQubits) :=
  fun p => T.job.gates.act (C.box h C.blank E)
    (tensorOfTwo (ket fun _ => false) (tensorOfFamily fun i => σ.part (p.2 i).2)) (p.1, fun i => (p.2 i).1)

private theorem law_joint {mode : HMode} [Phase] [Hosts G'] (h : C.WellFormed) (σ : C.State) {T : Template G'}
    (wf : T.WellFormed C.inputQubits C.outputQubits) (y : BitVec T.qubits) :
    (born (joint E h σ T)).map (fun p => List.ofFn p.1) (List.ofFn fun i : Fin T.qubits => y[i]) =
      .ofReal (T.probWithState C σ y) := by
  have job := wf.job_in (mode := mode) (m := ⟨True, mode.ext, mode.two⟩) ⟨fun _ => trivial, fun _ => id, fun _ => id⟩
    (.inl trivial)
  let _ : HMode := ⟨True, mode.ext, mode.two⟩
  have split (f : (Fin T.registerCount → BitVec C.otherQubits × BitVec C.otherQubits) → ℝ) :
      ∑ v, f v = ∑ κ : Fin T.registerCount → BitVec C.otherQubits, ∑ u : Fin T.registerCount → BitVec C.otherQubits,
        f fun i => (u i, κ i) :=
    ((Equiv.arrowProdEquivProdArrow (Fin T.registerCount) (fun _ => BitVec C.otherQubits) fun _ =>
      BitVec C.otherQubits).symm.sum_comp f).symm.trans
      (Fintype.sum_prod_type_right _)
  have one : nsq (joint E h σ T) = 1 := by
    have e (κ : Fin T.registerCount → BitVec C.otherQubits) :
        ∑ u : Fin T.registerCount → BitVec C.otherQubits, ∑ z, ‖joint E h σ T (z, fun i => (u i, κ i))‖ ^ 2 =
        ∏ i, nsq (σ.part (κ i)) := by
      have := HCirc.WF.nsq_act (β := C.box h C.blank E) job
        (tensorOfTwo (ket fun _ => false) (tensorOfFamily fun i => σ.part (κ i)))
      rw [nsq, Fintype.sum_prod_type_right] at this
      exact this.trans ((nsq_tensorOfTwo ..).trans (by rw [nsq_ket, one_mul]; exact nsq_tensorOfFamily _))
    rw [nsq, Fintype.sum_prod_type_right, split, Finset.sum_congr rfl fun κ _ => e κ]
    simp [← Fintype.prod_sum fun _ k => nsq (σ.part k), σ.sum_nsq_part]
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), template_probM_eq (eq_mixed σ)]
  refine congrArg _ ((real_map_born_fst one List.ofFn_injective _).trans ?_)
  refine (split _).trans (Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun v _ => congrArg (‖·‖ ^ 2) ?_)
  have zero : (fun _ => false) = fun i : Fin T.qubits => (0 : BitVec T.qubits)[i] := by simp
  simp only [joint, zero]
  exact Template.act_job h C.blank job 0 _ (y, v)

variable {mode : HMode} [Phase] [Hosts G']

/-- A plain template, run with the purification, has the outcomes that it has with `σ`. -/
theorem _root_.QL.Common.Template.law_jobM {T : Template G'} (h : C.WellFormed) (σ : C.State)
    (wf : T.WellFormed C.inputQubits C.outputQubits) (plain : T.Plain) (y : BitVec T.qubits)
    (mode_plain : ¬mode.allow := by exact id) :
    T.job.law (C.boxM h σ E) (List.ofFn fun i : Fin T.qubits => y[i]) = .ofReal (T.probWithState C σ y) := by
  have e : T.job.state (C.boxM h σ E) = joint E h σ T :=
    funext fun p => HBox.act_purify _ _ _ mode_plain (wf.job_plain plain) _ p.1 p.2
  rw [HJob.law, e]; exact law_joint (mode := mode) h σ wf y

theorem answers_boxM (h : C.WellFormed) (σ : C.State) (plain : ¬mode.allow := by exact id) :
    (C.boxM h σ E).Answers (C.specWithState σ G') :=
  ⟨fun _ => rfl, fun _ wf _ hμ y =>
    (hμ wf.template y).trans (Template.law_jobM h σ wf.template (wf.plain_template plain) y plain).symm⟩

end

theorem exists_outcomes (h : C.WellFormed) (σ : C.State) {G' : Type} [Gates G'] [Gates.Matrices G'] [Spelling G']
    {E : HEnv} [Spelling.Sound G' E] [mode : HMode] [Phase] [Hosts G'] (T : Template G') :
    ∃ ν : PMF (List Bool), ν.map some ∈ (C.specWithState σ G') T :=
  ⟨(born (joint E h σ T)).map fun p => List.ofFn p.1, fun wf y =>
    (PMF.map_apply_of_injective _ (Option.some_injective _) _).trans (law_joint (mode := mode) h σ wf y)⟩

theorem total_specM (h : C.WellFormed) (σ : C.State) (G' : Type := Crypto.Gate) [Gates G'] [Gates.Matrices G']
    [Spelling G'] {E : HEnv} [Spelling.Sound G' E] [HMode] [Phase] [Hosts G'] : (C.specWithState σ G').Total :=
  .mk fun T =>
  (exists_outcomes h σ T).elim fun _ h => ⟨_, h⟩

omit [Gates.Lawful G] in
theorem lawWithState_state (φ : C.Advice) (x) : C.lawWithState φ.state x = C.lawFrom φ x := by
  have e : C.probWithState φ.state x = C.probFrom φ x :=
    funext fun y => (probM_eq (state_eq_mixed φ) x y).trans (Fintype.sum_unique _)
  rw [lawWithState, lawFrom, e]

omit [Gates.Lawful G] in
theorem lawWithState_blank : C.lawWithState C.blank.state = C.law :=
  (funext (lawWithState_state C.blank)).trans lawFrom_blank

omit [Gates.Lawful G] in
/-- Copies of a pure state. -/
theorem template_probM_state {G' : Type} [Gates G'] [Gates.Matrices G'] (φ : C.Advice) (T : Template G') (y) :
    T.probWithState C φ.state y = T.probFrom C φ y :=
  (template_probM_eq (state_eq_mixed φ) T y).trans (Fintype.sum_unique _)

omit [Gates.Lawful G] in
theorem specWithState_state (φ : C.Advice) {G' : Type} [Gates G'] [Gates.Matrices G'] :
    C.specWithState φ.state G' = C.specFrom φ G' :=
  congrArg (Template.outcomes C.inputQubits C.outputQubits) (funext₂ (template_probM_state φ))

omit [Gates.Lawful G] in
theorem specWithState_blank {G' : Type} [Gates G'] [Gates.Matrices G'] : C.specWithState C.blank.state G' = C.spec G' :=
  (specWithState_state C.blank).trans specFrom_blank

omit [Gates G] [Gates.Matrices G] [Gates.Lawful G] in
/-- GUARD. Pure advice is a case of mixed advice: on the state `|φ⟩⟨φ|` runs and templates behave as on `φ`. -/
theorem pure_advice [Gates G] [Gates.Matrices G] {G' : Type} [Gates G'] [Gates.Matrices G'] {C : QuantumCircuit G}
    (φ : C.Advice) (σ : C.State) (pure : σ.1 = vecMulVec φ.1 (star φ.1)) :
    C.lawWithState σ = C.lawFrom φ ∧ C.specWithState σ G' = C.specFrom φ G' := by
  obtain rfl : σ = φ.state := Subtype.ext pure
  exact ⟨funext (lawWithState_state φ), specWithState_state φ⟩

end Common.QuantumCircuit

end QL
