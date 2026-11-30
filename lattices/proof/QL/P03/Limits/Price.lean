/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Limits
public import QL.P03.Quotient.Accept
import QL.Text.Alg.Law.Logged
public import QL.Quantum.Texts.Calls.Trusted
import QL.Prob.Coupling.Pmf
import QL.P03.Limits.Lower
import QL.Given.Programs.Basic
import QL.Quantum.Built.Prepare.Angle
import QL.Prob.Distance.Entropy
import Batteries.Data.BitVec.Lemmas
import Mathlib.Analysis.Normed.Group.Tannery
import QL.Num.Logs.Basic
import Crypto.Probability.Uniform
import QL.Prob.Distance.Rules
public import QL.Ket.Distance.Operator
import QL.LinAlg.Matrix.Inverse
public import QL.Algebra.AddChar.Fourier

/-! # Paper 3, Section 13.2: query lower bounds -/

public section

namespace QL.P03

open P02 Real Matrix Ket Alg Crypto Crypto.Quantum QL.Common Limits
open scoped ENNReal Matrix.Norms.L2Operator Kronecker

/-! ## The rotation `𝒰_ε` -/

section
variable {A σ : Type} [Fintype A] [DecidableEq A] {c : ℝ} {op op' : σ → Matrix A A ℂ} {l : List σ}

/-- The hybrid argument, for any unitary steps that agree except for the copies: these are replaced one at a time; then
(Close states). -/
theorem tv_born_foldl_le [Nonempty A] {copy : σ → Bool} (h : ∀ s ∈ l, IsUnitary (op s))
    (h' : ∀ s ∈ l, IsUnitary (op' s)) (close : ∀ s ∈ l, ‖op s - op' s‖ ≤ if copy s then c else 0)
    {ψ : A → ℂ} (hψ : nsq ψ = 1) :
    (born (l.foldl (fun ψ s => op s *ᵥ ψ) ψ)).totalVariation (born (l.foldl (fun ψ s => op' s *ᵥ ψ) ψ)) ≤
      l.countP copy * c := by
  have total : (l.map fun s => if copy s then c else 0).sum = l.countP copy * c := by
    simp [List.sum_map_ite, List.countP_eq_length_filter]
  have near := NearUpToPhase.wordProd fun s hs => ⟨h s hs, h' s hs, 1, norm_one, (one_smul ℂ (op' s)).symm ▸ close s hs⟩
  rw [foldl_mulVec, foldl_mulVec, ← total]
  exact near.tv_born_le hψ ((nsq_mulVec_of_isometry _ (IsUnitary.wordProd h) ψ).trans hψ)
    ((nsq_mulVec_of_isometry _ (IsUnitary.wordProd h') ψ).trans hψ)

end

variable {n p w Q : ℕ} {x : Fin n → ℤ} {ε c : ℝ}

/-- The rotation of one qubit by the angle `ϑ`. -/
private noncomputable def rot (ϑ : ℝ) : Matrix Bool Bool ℂ :=
  (ByBits.rotBy ϑ).submatrix (finTwoEquiv : ZMod 2 ≃ Bool).symm (finTwoEquiv : ZMod 2 ≃ Bool).symm

/-- The angle of the rotation: `2 ϑ - π/2 = arcsin (2 ε cos 2π ⟪x, y⟫)`. -/
private noncomputable def angle (p : ℕ) (x : Fin n → ℤ) (ε : ℝ) (y : Grid p n) : ℝ :=
  π / 4 + arcsin (2 * bias x ε y - 1) / 2

theorem Limits.abs_bias_le (h0 : 0 ≤ ε) (y : Grid p n) : |bias x ε y - 1 / 2| ≤ ε := by
  rw [bias, add_sub_cancel_left, abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_right h0 (abs_cos_le_one _)

private theorem sqrt_bias (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 4) (y : Grid p n) :
    √(bias x ε y) = sin (angle p x ε y) ∧ √(1 - bias x ε y) = cos (angle p x ε y) := by
  obtain ⟨lower, upper⟩ := abs_le.1 (abs_bias_le (x := x) h0 y)
  have double : 2 * angle p x ε y = arcsin (2 * bias x ε y - 1) + π / 2 := by
    rw [angle]
    ring
  have nonneg : 0 ≤ angle p x ε y := by linarith [neg_pi_div_two_le_arcsin (2 * bias x ε y - 1)]
  have acute : angle p x ε y ≤ π / 2 := by linarith [arcsin_le_pi_div_two (2 * bias x ε y - 1)]
  have cos_sq_eq : cos (angle p x ε y) ^ 2 = 1 - bias x ε y := by
    rw [cos_sq, double, cos_add_pi_div_two, sin_arcsin (by linarith) (by linarith)]
    ring
  have sin_sq_eq : sin (angle p x ε y) ^ 2 = bias x ε y := by rw [sin_sq, cos_sq_eq, sub_sub_cancel]
  constructor
  · rw [← sin_sq_eq, sqrt_sq (sin_nonneg_of_mem_Icc ⟨nonneg, by linarith [pi_pos]⟩)]
  · rw [← cos_sq_eq, sqrt_sq (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], acute⟩)]

private theorem rotation_eq (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 4) : rotation p x ε = ctl fun y => rot (angle p x ε y) := by
  ext ⟨y, _ | _⟩ ⟨y', _ | _⟩ <;> by_cases h : y = y' <;>
    simp [rotation, ctl, rot, Ket.rot, h, sqrt_bias h0 h1] <;> rfl

/-- The angle differs from `π/4` by at most `1/2 · π/2 · 2ε`. -/
private theorem abs_angle_sub_le (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 4) (y : Grid p n) :
    |angle p x ε y - π / 4| ≤ 1 / 2 * (π / 2) * (2 * ε) := by
  obtain ⟨lower, upper⟩ := abs_le.1 (abs_bias_le (x := x) h0 y)
  have jordan := mul_abs_le_abs_sin (abs_le.2 (arcsin_mem_Icc (2 * bias x ε y - 1)))
  rw [sin_arcsin (by linarith) (by linarith), div_mul_eq_mul_div, div_le_iff₀' pi_pos] at jordan
  calc _ = 1 / 2 * |arcsin (2 * bias x ε y - 1)| := by rw [angle, add_sub_cancel_left, abs_div, abs_two]; ring
    _ ≤ 1 / 2 * (π / 2) * |2 * bias x ε y - 1| := by linarith
    _ ≤ _ := by gcongr; exact abs_le.2 ⟨by linarith, by linarith⟩

/-- PAPER. P03 Section 13.2: `𝒰_ε` is a unitary operator. -/
theorem isUnitary_rotation (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 4) : IsUnitary (rotation p x ε) :=
  rotation_eq h0 h1 ▸ isUnitary_ctl fun _ => (ByBits.isUnitary_rotBy _).submatrix _

/-- PAPER. P03 Section 13.2: the image of `|y⟩|0⟩`; a measurement of the last qubit gives `1` with probability
`a_ε(y)`. -/
theorem born_rotation (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 4) (y : Grid p n) :
    rotation p x ε *ᵥ ket (y, false) = (√(1 - bias x ε y) : ℂ) • ket (y, false) + (√(bias x ε y) : ℂ) • ket (y, true) ∧
      ‖(rotation p x ε *ᵥ ket (y, false)) (y, true)‖ ^ 2 = bias x ε y := by
  constructor
  · ext ⟨y', u⟩
    by_cases h : y' = y <;> cases u <;> simp [rotation, h]
  · have nonneg : 0 ≤ bias x ε y := by linarith [(abs_le.1 (abs_bias_le (x := x) h0 y)).1]
    simp [rotation, sq_sqrt nonneg]

/-- PAPER. P03 Section 13.2: `𝒰_0` is a fixed rotation of one qubit, and the outcome is a uniform bit. -/
theorem rotation_zero :
    rotation p x 0 = (1 ⊗ₖ of fun u v : Bool => if u = v ∨ u = true then (√(1 / 2) : ℂ) else -(√(1 / 2) : ℂ)) ∧
      ∀ y : Grid p n, bias x 0 y = 1 / 2 := by
  have half (y : Grid p n) : bias x 0 y = 1 / 2 := by simp [bias]
  refine ⟨?_, half⟩
  ext ⟨y, u⟩ ⟨y', v⟩
  simp only [rotation, half, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  by_cases h : y = y' <;> cases u <;> cases v <;> simp [h]

/-- `‖𝒰_ε - 𝒰_0‖ ≤ π ε / 2`. -/
private theorem close_rotation (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 4) :
    ‖rotation p x 0 - rotation p x ε‖ ≤ π / 2 * ε := by
  rw [rotation_eq h0 h1, rotation_eq le_rfl (by norm_num)]
  refine norm_ctl_sub_le (by positivity) fun y => norm_submatrix_sub_le ?_ (Equiv.injective _) (Equiv.injective _)
  have fixed : angle p x 0 y = π / 4 := by simp [angle, bias]
  calc _ ≤ |angle p x 0 y - angle p x ε y| := ByBits.norm_rotBy_sub_le ..
    _ ≤ 1 / 2 * (π / 2) * (2 * ε) := by rw [fixed, abs_sub_comm]; exact abs_angle_sub_le h0 h1 y
    _ = _ := by ring

/-! ## Circuits with copies of `𝒰` -/

/-- The grid point determines all bits but the last. -/
private theorem getElem_eq_of_point {p : ℕ} {z z' : BitVec (n * p + 1)} (grid : (point z).1 = (point z').1)
    (m : Fin (n * p)) : z[m.castSucc] = z'[m.castSucc] := by
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective m
  have digits := (ZMod.natCast_eq_natCast_iff' ..).1 (congrFun grid i)
  rw [Nat.mod_eq_of_lt (BitVec.isLt _), Nat.mod_eq_of_lt (BitVec.isLt _)] at digits
  simpa only [getElem_pick, Fin.getElem_fin] using congrArg (·[j.1]) (BitVec.eq_of_toNat_eq digits)

private theorem point_injective {p : ℕ} : (point (n := n) (p := p)).Injective := by
  intro z z' h
  obtain ⟨grid, bit⟩ := Prod.mk.inj h
  ext k hk
  exact Fin.lastCases (motive := fun k => z[k] = z'[k]) bit (getElem_eq_of_point grid) ⟨k, hk⟩

private theorem point_surjective {p : ℕ} : (point (n := n) (p := p)).Surjective :=
  ((Fintype.bijective_iff_injective_and_card _).2 ⟨point_injective, by simp [pow_succ, ← pow_mul, mul_comm]⟩).2

private theorem submatrix_ctl_apply {A B R : Type} [DecidableEq A] [DecidableEq B] [DecidableEq R] (e : B ≃ R × A)
    (on : R → Bool) (M : Matrix A A ℂ) (u v : B) :
    (ctl fun r => if on r then M else 1).submatrix e e u v =
      if on (e v).1 then if (e u).1 = (e v).1 then M (e u).2 (e v).2 else 0 else if u = v then 1 else 0 := by
  simp only [← e.apply_eq_iff_eq, Prod.ext_iff]
  by_cases h : (e u).1 = (e v).1 <;> by_cases h' : on (e v).1 <;> simp [ctl, h, h', one_apply]

variable {G : Type} [Gates G] [Gates.Matrices G]

/-- A copy is the operator, or the identity, for each content of the other qubits. -/
private theorem exists_mat_eq {inv cs q} (h : Step.WF (G := G) (n := n) (p := p) (w := w) (.inr (inv, cs, q))) :
    ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R) (e : BitVec w ≃ R × Grid p n × Bool) (on : R → Bool), ∀ U,
      Step.mat (G := G) U (.inr (inv, cs, q)) =
        (ctl fun r => if on r then bif inv then Uᴴ else U else 1).submatrix e e := by
  let f (u : BitVec w) : ({i // ∀ j, q j ≠ i} → Bool) × Grid p n × Bool := (fun i => u[i.1], point (pick q u))
  have agree u v : (f u).1 = (f v).1 ↔ AgreeOff q u v :=
    ⟨fun e i hi => congrFun e ⟨i, hi⟩, fun e => funext fun i => e _ i.2⟩
  have inj : f.Injective := fun u v e => by
    rw [← setBits_pick ((agree ..).1 (congrArg Prod.fst e)), ← point_injective (congrArg Prod.snd e),
      setBits_pick fun _ _ => rfl]
  have surj : f.Surjective := fun ⟨r, a⟩ => by
    obtain ⟨z, rfl⟩ := point_surjective a
    let rest : BitVec w := .ofFnLE fun i => if h : ∀ j, q j ≠ i then r ⟨i, h⟩ else false
    refine ⟨setBits q z rest, Prod.ext (funext fun i => ?_) (congrArg point (pick_setBits h.1 ..))⟩
    refine (agreeOff_setBits _ _ _ _ i.2).symm.trans ?_
    exact (BitVec.getElem_ofFnLE ..).trans (dite_eq_left i.2)
  refine ⟨_, inferInstance, inferInstance, .ofBijective f ⟨inj, surj⟩, fun r => ∀ i, i.1 ∈ cs → r i, fun U => ?_⟩
  ext u v
  refine .trans ?_ (submatrix_ctl_apply ..).symm
  refine if_congr (.trans ?_ decide_eq_true_iff.symm) (if_congr (agree ..).symm rfl rfl) rfl
  exact ⟨fun k i => k i, fun k c hc => k ⟨c, fun j e => h.2 j (e ▸ hc)⟩ hc⟩

variable [Gates.Lawful G] {U V : GridOp n p} {σ : Start G n p}

private theorem isUnitary_mat (hU : IsUnitary U) : ∀ {s : Step G n p w}, s.WF → IsUnitary (s.mat U)
  | .inl g, _ => g.isUnitary
  | .inr (inv, cs, q), h => by
    obtain ⟨_, _, _, e, on, he⟩ := exists_mat_eq h
    rw [he]
    refine (isUnitary_ctl fun r => ?_).submatrix e
    split_ifs <;> cases inv
    exacts [hU, hU.adj, .one, .one]

omit [Gates.Lawful G] in
/-- The bound for `‖U - V‖` holds for the controlled unitaries and for the inverses. -/
private theorem close_mat (hc : 0 ≤ c) (h : ‖U - V‖ ≤ c) :
    ∀ {s : Step G n p w}, s.WF → ‖s.mat U - s.mat V‖ ≤ if s.isRight then c else 0
  | .inl _, _ => (congrArg _ (sub_self _)).trans_le norm_zero.le
  | .inr (inv, cs, q), wf => by
    obtain ⟨_, _, _, e, on, he⟩ := exists_mat_eq wf
    rw [he, he]
    refine norm_submatrix_sub_le (norm_ctl_sub_le hc fun r => ?_) e.injective e.injective
    split_ifs
    · cases inv
      exacts [h, by rwa [Bool.cond_true, Bool.cond_true, ← conjTranspose_sub, l2_opNorm_conjTranspose]]
    · simpa

/-- The grid point is only a control. -/
private def Controlled (U : GridOp n p) : Prop := ∀ u v, U u v ≠ 0 → u.1 = v.1

private theorem controlled_rotation : Controlled (rotation p x ε) := fun _ _ ne =>
  by_contra fun moved => ne (ite_eq_right moved)

/-- A step keeps the contents of the qubits that are only controls. -/
private theorem getElem_eq_of_mat_ne_zero (hU : Controlled U) {i : Fin w} {z y : BitVec w} :
    ∀ {s : Step G n p w}, i ∉ s.target → s.mat U z y ≠ 0 → z[i] = y[i]
  | .inl g, off, ne =>
    getElem_eq_of_circuitOp_ne_zero (l := [g]) (List.forall_mem_singleton.2 off)
      (by simpa [circuitOperator, Step.mat] using ne)
  | .inr (inv, cs, q), off, ne => by
    simp only [Step.mat, onQubits, of_apply] at ne
    split_ifs at ne with on agree same
    · have grid : (point (pick q z)).1 = (point (pick q y)).1 := by
        cases inv
        exacts [hU _ _ ne, (hU _ _ (star_ne_zero.1 ne)).symm]
      by_cases outside : ∀ j, q j ≠ i
      · exact agree i outside
      obtain ⟨j, rfl⟩ : ∃ j, q j = i := by simpa using outside
      induction j using Fin.lastCases with
      | last => exact (off rfl).elim
      | cast m => exact (getElem_pick q z _).symm.trans ((getElem_eq_of_point grid m).trans (getElem_pick q y _))
    · exact (ne rfl).elim
    · rw [same]
    · exact (ne rfl).elim

/-- With the rotation `𝒰_ε`, a step is unitary, keeps its controls, and is close to the step with `𝒰_0`. -/
theorem Limits.Step.WF.mat_rotation {s : Step G n p w} (wf : s.WF) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 4) :
    IsUnitary (s.mat (rotation p x ε)) ∧ (∀ i ∉ s.target, ∀ z y, s.mat (rotation p x ε) z y ≠ 0 → z[i] = y[i]) ∧
      ‖s.mat (rotation p x 0) - s.mat (rotation p x ε)‖ ≤ if s.isRight then π / 2 * ε else 0 :=
  ⟨isUnitary_mat (isUnitary_rotation h0 h1) wf, fun _ off _ _ => getElem_eq_of_mat_ne_zero controlled_rotation off,
    close_mat (by positivity) (close_rotation h0 h1) wf⟩

/-- The measurements are deferred. -/
private theorem sum_branches (hU : Controlled U) {C : Limits.Circ G n p} (wf : C.WF) (ψ y) :
    ((branches U C.2 ψ).map (‖· y‖ ^ 2)).sum =
      ‖(C.2.filterMap Sum.getLeft?).foldl (fun ψ s => s.mat U *ᵥ ψ) ψ y‖ ^ 2 := by
  have states (l : List (Step G n p C.1 ⊕ Fin C.1)) (ψ) :
      (QuantumCircuit.recorded (Step.mat U) id l ψ).map (·.2) = branches U l ψ := by
    induction l generalizing ψ with
    | nil => rfl
    | cons s l ih => cases s <;> simp [QuantumCircuit.recorded, branches, ← ih, Function.comp_def]
  have deferred := QuantumCircuit.sum_recorded (op := Step.mat U) (bits := id)
    (wf.measured.imp fun control q g e e' _ _ => getElem_eq_of_mat_ne_zero hU (control q g e e')) 1 ψ y
  simpa [← states, Function.comp_def] using deferred

omit [Gates.Matrices G] [Gates.Lawful G] in
private theorem Limits.Circ.WF.of_mem {C : Limits.Circ G n p} (wf : C.WF) {s}
    (hs : s ∈ C.2.filterMap Sum.getLeft?) : s.WF :=
  wf.steps s (by simpa [List.mem_filterMap] using hs)

open _root_.Classical in
/-- The outcome of the measurement of all qubits. -/
private noncomputable def outcome (σ : Start G n p) (U : GridOp n p) :
    RandomFunction (Limits.Circ G n p) fun _ => List Bool := fun C =>
  if C.WF then
    ((σ C).bind fun ψ₀ => born ((C.2.filterMap Sum.getLeft?).foldl (fun ψ s => s.mat U *ᵥ ψ) ψ₀.1)).map
      fun y => some (.ofFn fun i : Fin C.1 => y[i])
  else .pure none

private theorem outcome_mem (hU : IsUnitary U) (control : Controlled U) (C : Limits.Circ G n p) :
    outcome σ U C ∈ circuits G σ U C := by
  intro wf y
  have inj : Function.Injective fun y : BitVec C.1 => some (List.ofFn fun i : Fin C.1 => y[i]) := fun _ _ e =>
    bitList_injective (Option.some.inj e)
  rw [outcome, ite_eq_left wf, PMF.map_apply]
  refine (tsum_eq_single y fun y' ne => ite_eq_right (inj.ne ne.symm)).trans ((ite_eq_left rfl).trans ?_)
  refine (PMF.bind_apply ..).trans (tsum_congr fun ψ₀ => congrArg (σ C ψ₀ * ·) ?_)
  rw [sum_branches control wf, born,
    dite_eq_left ((nsq_foldl (fun s hs => isUnitary_mat hU (wf.of_mem hs)) _).trans ψ₀.2)]
  rfl

omit [Gates.Matrices G] [Gates.Lawful G] in
/-- Witness (non-vacuity): all qubits may be fresh. -/
theorem nonempty_start : Nonempty (Start G n p) := ⟨fun _ => .pure ⟨ket 0, nsq_ket 0⟩⟩

/-- Witness (non-vacuity): the oracle of Proposition 13.2 (a) exists. -/
theorem total_circuits (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 4) : (circuits G σ (rotation p x ε)).Total :=
  ⟨fun C => ⟨_, outcome_mem (isUnitary_rotation h0 h1) controlled_rotation C⟩⟩

private theorem tv_outcome_le (hU : IsUnitary U) (hV : IsUnitary V) (hc : 0 ≤ c) (h : ‖U - V‖ ≤ c)
    (C : Limits.Circ G n p) : (outcome σ U C).totalVariation (outcome σ V C) ≤ C.copies * c := by
  unfold outcome
  split_ifs with wf
  · refine (PMF.tv_map_le ..).trans (PMF.tv_bind_le_of_forall fun ψ₀ _ => tv_born_foldl_le ?_ ?_ ?_ ψ₀.2)
    · exact fun s hs => isUnitary_mat hU (wf.of_mem hs)
    · exact fun s hs => isUnitary_mat hV (wf.of_mem hs)
    · exact fun s hs => close_mat hc h (wf.of_mem hs)
  · rw [PMF.tv_self]
    positivity

/-! ## Proposition 13.2, for parties -/

section
open Cryptography
variable {S : Interface} {α : Type} {K K' : ∀ q, PMF (S.Answer q)} {u : Process S α} {price : S.Query → ℕ} {N : ℕ}

private theorem dist_text (fair : u.Fair ⊤ N) : u.text.Dist (.one (besideBits K)) (u.call K) := by
  have laws : Laws.fair.add (.one K) = .one (besideBits K) := funext fun | .inl _ => rfl | .inr _ => rfl
  exact laws ▸ fair.dist_text fun _ _ _ _ => trivial

private theorem wp_price_le (fair : u.Fair ⊤ N) (hQ : u.Costs price Q) {w : (coinSig ⊞ S).Query → ℝ≥0∞}
    (h : ∀ q, w q ≤ .ofReal c * (Sum.elim 0 fun q => price q : (coinSig ⊞ S).Query → ℝ≥0∞) q) :
    u.text.wp ((Laws.one (besideBits K)).fn w) 0 0 ≤ .ofReal (Q * c) := by
  calc _ ≤ ENNReal.ofReal c * u.text.wp ((Laws.one (besideBits K)).fn (Sum.elim 0 fun q => price q)) 0 0 :=
        wp_price_le_mul zero_le fun q _ => h q
    _ ≤ ENNReal.ofReal c * Q := mul_le_mul_right ((wp_mono_laws (L' := .on (AllowedAnswers.add (S := coinSig) ⊤ ⊤))
        (by rintro (_ | _) _ _ _ _ <;> trivial) le_rfl le_rfl).trans (fair.costs_text hQ.costsOn)) _
    _ = _ := by rw [ENNReal.ofReal_mul Q.cast_nonneg, ENNReal.ofReal_natCast, mul_comm]

/-- The runs are coupled call by call, with the same random bits;
the bounds for the calls add up along the run for `K`. -/
private theorem tv_le_of_price (hc : 0 ≤ c) (h : ∀ q, (K q).totalVariation (K' q) ≤ price q * c) (fair : u.Fair ⊤ N)
    (hQ : u.Costs price Q) : (u.call K).totalVariation (u.call K') ≤ Q * c := by
  refine Law.tv_le_of_coupling (dist_text fair) (dist_text fair) (by positivity) (wp_price_le fair hQ ?_)
  rintro (k | q)
  · simp [besideBits]
  · calc _ ≤ ENNReal.ofReal (price q * c) := ENNReal.ofReal_le_ofReal (h q)
      _ = ENNReal.ofReal c * price q := by
        rw [ENNReal.ofReal_mul (price q).cast_nonneg, ENNReal.ofReal_natCast, mul_comm]

/-- The sequences of all answers and random bits in the runs of a party. -/
private def Path : Process S α → Type
  | .ret _ => Unit
  | .ask _ k => Σ a, Path (k a)
  | .draw _ k => Σ b, Path (k b)

/-- The output is a function of the sequence. -/
private def output : ∀ u : Process S α, Path u → α
  | .ret a, _ => a
  | .ask _ k, z => output (k z.1) z.2
  | .draw _ k, z => output (k z.1) z.2

variable (K) in
/-- The distribution of the sequence. -/
private noncomputable def pathLaw : ∀ u : Process S α, PMF (Path u)
  | .ret _ => .pure ()
  | .ask q k => (K q).sigma fun a => pathLaw (k a)
  | .draw μ k => μ.sigma fun b => pathLaw (k b)

private theorem map_output (u : Process S α) : (pathLaw K u).map (output u) = u.call K := by
  induction u with
  | ret => exact PMF.pure_map ..
  | _ _ k ih => exact (PMF.map_sigma ..).trans (congrArg _ (funext ih))

/-- The chain rule for the sequence of all answers and random bits. -/
private theorem kl_pathLaw_le {D : ℝ≥0∞} (h : ∀ q, (K q).kl (K' q) ≤ D) (hQ : u.Calls Q) :
    (pathLaw K u).kl (pathLaw K' u) ≤ Q * D := by
  induction u generalizing Q with
  | ret => exact (PMF.kl_self _).trans_le zero_le
  | draw μ k ih => exact (PMF.kl_sigma_le fun b hb => ih b (hQ b hb)).trans_eq (by simp)
  | ask q k ih =>
    obtain ⟨Q, rfl⟩ := Nat.exists_eq_add_of_le hQ.1
    refine (PMF.kl_sigma_le fun a _ => ih a (hQ.2 a)).trans ?_
    grw [h q, Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- Pinsker's inequality for the sequence. -/
private theorem tv_le_of_kl (hc : 0 ≤ c) (h : ∀ q, (K q).kl (K' q) ≤ .ofReal c) (hQ : u.Calls Q) :
    (u.call K).totalVariation (u.call K') ≤ √(Q * c / 2) := by
  rw [← map_output, ← map_output]
  refine (PMF.tv_map_le ..).trans (PMF.tv_le_sqrt_kl (by positivity) ((kl_pathLaw_le h hQ).trans_eq ?_))
  rw [ENNReal.ofReal_mul Q.cast_nonneg, ENNReal.ofReal_natCast]

/-! ## From parties to programs that halt with probability one -/

variable (price Q) in
/-- The party stops before the prices of its queries exceed `Q`; `s` has been spent. -/
private def cut : Process S (Option α) → ℕ → Process S (Option α)
  | .ret a, _ => .ret a
  | .ask q k, s => if s + price q ≤ Q then .ask q fun a => cut (k a) (s + price q) else .ret none
  | .draw μ k, s => .draw μ fun b => cut (k b) s

variable {u : Process S (Option α)} {s : ℕ}

private theorem fair_cut (fair : u.Fair ⊤ N) : (cut Q price u s).Fair ⊤ N := by
  induction fair generalizing s with
  | ret => exact .ret
  | coin _ ih => exact .coin fun b => ih b
  | ask _ ih =>
    rw [cut]
    split
    exacts [.ask fun a ha => ih a ha, .ret]

private theorem costs_cut : (cut Q price u s).Costs price (Q - s) := by
  induction u generalizing s with
  | ret => trivial
  | draw μ k ih => exact fun b _ => ih b
  | ask q k ih =>
    rw [cut]
    split
    exacts [⟨by omega, fun a => Nat.sub_sub .. ▸ ih a⟩, trivial]

variable (price K) in
/-- The oracle `K`, which adds up the prices. -/
private noncomputable def meter (q : S.Query) (s : ℕ) : PMF (S.Answer q × ℕ) := (K q).map (·, s + price q)

/-- The executions that keep to the budget are not cut. -/
private theorem mean_le_cut (g : Option α → ℝ≥0∞) :
    ∑' z, u.run (meter K price) s z * (if z.2 ≤ Q then g z.1 else 0) ≤
      if s ≤ Q then ∑' o, (cut Q price u s).call K o * g o else 0 := by
  induction u generalizing s with
  | ret a => simp only [Process.run, cut, Process.call, PMF.tsum_pure_mul, le_refl]
  | draw μ k ih =>
    simp only [Process.run, cut, Process.call, PMF.tsum_bind_mul]
    refine (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b) _).trans_eq ?_
    split <;> simp
  | ask q k ih =>
    simp only [Process.run, meter, PMF.tsum_bind_mul, PMF.tsum_map_mul]
    refine (ENNReal.tsum_le_tsum fun a => mul_le_mul_right (ih a) _).trans ?_
    by_cases within : s + price q ≤ Q
    · simp only [cut, within, le_of_add_le_left within, ite_true, Process.call, PMF.tsum_bind_mul, le_refl]
    · simp [within]

end

section
open Filter Topology Cryptography ProgramTable
variable {I γ : Type} {O : I → Type} [Enc I] [Dec I] [∀ y, Enc (O y)] {𝒪 𝒪' : RandomFunction I O} {price : I → ℕ}
  {E : List I → Prop} {A : Algorithm γ} {μ ν : PMF γ}

/-- Laws that dominate, point by point, numbers that tend to `μ` tend to `μ`. -/
private theorem tendsto_tv {ρ : ℕ → PMF γ} {a : ℕ → γ → ℝ≥0∞} (lim : ∀ y, Tendsto (a · y) atTop (𝓝 (μ y)))
    (le : ∀ T y, a T y ≤ ρ T y) : Tendsto (fun T => μ.totalVariation (ρ T)) atTop (𝓝 0) := by
  let gap (T y) : ℝ := (μ y - a T y).toReal
  have fin (T y) : μ y - a T y ≠ ⊤ := ENNReal.sub_ne_top (μ.apply_ne_top y)
  have gap_le (T y) : ‖gap T y‖ ≤ μ.real y :=
    (norm_of_nonneg ENNReal.toReal_nonneg).trans_le (ENNReal.toReal_mono (μ.apply_ne_top y) tsub_le_self)
  have small (y) : Tendsto (gap · y) atTop (𝓝 0) := by
    have sub := ENNReal.Tendsto.sub (tendsto_const_nhds (x := μ y)) (lim y) (.inl (μ.apply_ne_top y))
    rw [tsub_self] at sub
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp sub
  have total := tendsto_tsum_of_dominated_convergence μ.summable_real small (.of_forall gap_le)
  rw [tsum_zero] at total
  refine squeeze_zero (fun _ => PMF.tv_nonneg ..) (fun T => ?_) total
  refine PMF.tv_le_of_hasSum (μ.summable_real.of_norm_bounded (gap_le T)).hasSum (fun _ => ENNReal.toReal_nonneg)
    fun y => ?_
  have cover : μ y ≤ ρ T y + (μ y - a T y) := le_add_tsub.trans (by gcongr; exact le T y)
  exact ENNReal.toReal_le_add cover ((ρ T).apply_ne_top y) (fin T y)

variable (O A) in
/-- `T` steps of the program. -/
private noncomputable def steps (T : ℕ) : Process (askSig I O) (Option (BitVec (A.m T))) :=
  toProc (withCoin (askWord O)) (askPlayed A.prog (A.told T) A.input (A.W T) T (A.m T))

/-- The party plays the runs that halt in time and keep to the budget. -/
private theorem prob_le_cut (hE : ∀ l, E l → (l.map price).sum ≤ Q) (T : ℕ) (y₀ y : γ) :
    ((𝒪.onWords (A.W T)).law.prob A.prog (A.told T) T A.input fun r =>
        QueriesIn E r.side.base.log ∧ A.read T r.out = y) ≤
      ((cut Q price (steps O A T) 0).call 𝒪).map (·.elim y₀ (A.read T)) y := by
  classical
  let spent (l : Log (A.W T)) : ℕ := ((l.map fun e => readQuery e.1).map price).sum
  have answers (t : Transcript (oracleAndCoin (A.W T))) (q) : (askWord O q).run (meter (S := askSig I O) 𝒪 price)
      (spent t.base.log) = (𝒪.onWords _ t q).map fun a => (a, spent ((q, a) :: t.base.log)) := by
    same_draws [RandomFunction.onWords, askWord, Process.run_bind, Process.run_query (S := askSig I O), meter, add_comm]
  let hit (o : Option (BitVec (A.m T))) : ℝ≥0∞ := o.elim 0 fun r => if y = A.read T r then 1 else 0
  calc _ ≤ (𝒪.onWords (A.W T)).law.mean A.prog (A.told T) T A.input fun r =>
          if spent r.side.base.log ≤ Q then hit (some r.out) else 0 := by
        refine OracleLaw.mean_mono fun r => ?_
        split
        · next h => simp [hit, spent, hE _ h.1.read, h.2, -List.map_map]
        · exact zero_le
    _ ≤ ∑' z, (steps O A T).run (meter (S := askSig I O) 𝒪 price) 0 z * (if z.2 ≤ Q then hit z.1 else 0) := by
        refine (kernel_mean_le (φ := spent) answers fun r s => if s ≤ Q then hit (some r) else 0).trans_eq ?_
        refine tsum_congr ?_
        rintro ⟨_ | _, _⟩
        · simp [hit]
        · rfl
    _ ≤ ∑' o, (cut Q price (steps O A T) 0).call 𝒪 o * hit o := (mean_le_cut hit).trans_eq (ite_eq_left Q.zero_le)
    _ ≤ _ := by
        rw [PMF.map_apply]
        refine ENNReal.tsum_le_tsum ?_
        rintro (_ | r)
        · simp [hit]
        · by_cases y = A.read T r <;> simp [hit, *]

/-- A bound for all parties that keep to the budget holds for the programs that halt with probability one. -/
private theorem tv_le_of_parties [∀ y, Enc.Injective (O y)] {L L' : OracleClass I O} (hμ : A.Ends L E μ)
    (hν : A.Ends L' E ν) (mem : ∀ y, 𝒪 y ∈ L y) (mem' : ∀ y, 𝒪' y ∈ L' y) (hE : ∀ l, E l → (l.map price).sum ≤ Q)
    (h : ∀ {m} {u : Process (askSig I O) (Option (BitVec m))} {N}, u.Fair ⊤ N → u.Costs price Q →
      (u.call 𝒪).totalVariation (u.call 𝒪') ≤ c) : μ.totalVariation ν ≤ c := by
  let law (𝒪 : RandomFunction I O) (T : ℕ) : PMF γ :=
    ((cut Q price (steps O A T) 0).call 𝒪).map (·.elim μ.support_nonempty.choose (A.read T))
  have near {𝒪 : RandomFunction I O} {L μ} (ends : A.Ends L E μ) (mem : ∀ y, 𝒪 y ∈ L y) :
      Tendsto (fun T => μ.totalVariation (law 𝒪 T)) atTop (𝓝 0) := by
    have obeys (W) : Obeys (𝒪.onWords W) L := fun t q y query => by
      obtain ⟨_, rfl, answers⟩ := RandomFunction.obeys_onWords (𝒪 := 𝒪) t q y query
      exact ⟨_, mem y, answers⟩
    exact tendsto_tv (ends.2 _ obeys) fun T => prob_le_cut hE T _
  have close (T) : (law 𝒪 T).totalVariation (law 𝒪' T) ≤ c := by
    obtain ⟨N, fair⟩ : ∃ N, (steps O A T).Fair ⊤ N := exists_fair_withCoin (fun _ => ⟨1, .ask fun _ _ => .ret⟩) _
    exact (PMF.tv_map_le ..).trans (h (fair_cut fair) costs_cut)
  have lim := ((near hμ mem).add (near hν mem')).add_const c
  rw [add_zero, zero_add] at lim
  refine ge_of_tendsto' lim fun T => ?_
  linarith [μ.tv_triangle (law 𝒪 T) ν, (law 𝒪 T).tv_triangle (law 𝒪' T) ν, ν.tv_comm (law 𝒪' T), close T]

omit [Dec I] in
/-- The bounds for the answers to the queries add up. -/
theorem Limits.Algorithm.Ends.tv_le_of_price [Nonempty I] [Enc.Injective I] [∀ y, Enc.Injective (O y)]
    {L L' : OracleClass I O} (hμ : A.Ends L E μ) (hν : A.Ends L' E ν) (mem : ∀ y, 𝒪 y ∈ L y) (mem' : ∀ y, 𝒪' y ∈ L' y)
    (hE : ∀ l, E l → (l.map price).sum ≤ Q) (hc : 0 ≤ c) (each : ∀ y, (𝒪 y).totalVariation (𝒪' y) ≤ price y * c) :
    μ.totalVariation ν ≤ Q * c :=
  let _ : Dec I := ⟨Function.invFun enc, Function.leftInverse_invFun Enc.Injective.inj⟩
  tv_le_of_parties hμ hν mem mem' hE (P03.tv_le_of_price (S := askSig _ _) hc each)

end

variable (G) in
/-- Nothing is assumed. P03 Proposition 13.2 (a), for every set of gates. -/
theorem priceQuantum [Enc G] [Enc.Injective G] : PriceQuantum G := by
  intro n p Q x ε σ γ A μ ν few _ _ _ h0 h1 hμ hν
  have : Nonempty (Limits.Circ G n p) := ⟨⟨0, []⟩⟩
  have unit := isUnitary_rotation (p := p) (x := x) h0 h1
  have unit₀ := isUnitary_rotation (p := p) (x := x) le_rfl (by norm_num)
  have each := tv_outcome_le (σ := σ) unit₀ unit (by positivity) (close_rotation h0 h1)
  rw [PMF.tv_comm]
  calc ν.totalVariation μ ≤ Q * (π / 2 * ε) := hν.tv_le_of_price hμ (outcome_mem unit₀ controlled_rotation)
        (outcome_mem unit controlled_rotation) (fun _ => And.right) (by positivity) each
    _ ≤ Q * (3.15 / 2 * ε) := by gcongr; exact pi_lt_d2.le
    _ ≤ _ := by linarith [mul_nonneg Q.cast_nonneg h0]

/-- The Kullback-Leibler divergence of a uniform bit with respect to a bit with probabilities `1/2 ± t`. -/
private theorem kl_bit {μ ν : PMF Bool} {t : ℝ} (ht : |t| < 1 / 2) (hμ : μ.real true = 1 / 2 + t)
    (hν : ν.real true = 1 / 2) : ν.kl μ = .ofReal (-(1 / 2) * log (1 - 4 * t ^ 2)) := by
  obtain ⟨lower, upper⟩ := abs_lt.1 ht
  have plus : 0 < 1 / 2 + t := by linarith
  have minus : 0 < 1 / 2 - t := by linarith
  have hμ' : μ.real false = 1 / 2 - t := by linarith [μ.real_false]
  have hν' : ν.real false = 1 / 2 := by linarith [ν.real_false]
  have pos : ∀ b, 0 < μ.real b := Bool.forall_bool.2 ⟨by linarith, by linarith⟩
  rw [PMF.kl_eq_sum pos, Fintype.sum_bool, hμ, hν, hμ', hν', show 1 - 4 * t ^ 2 = 4 * (1 / 2 + t) * (1 / 2 - t) by ring]
  exact congrArg _ (by logs)

/-- `-Q/2 ln (1 - 4 ε²) ≤ 8/3 Q ε²`, as `4 ε² ≤ 1/4`. -/
private theorem neg_log_le (small : 4 * ε ^ 2 ≤ 1 / 4) : Q * (-(1 / 2) * log (1 - 4 * ε ^ 2)) ≤ 8 / 3 * Q * ε ^ 2 := by
  have pos : 0 < 1 - 4 * ε ^ 2 := by linarith
  have inv : (1 - 4 * ε ^ 2)⁻¹ ≤ 1 + 16 / 3 * ε ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ pos]
    nlinarith [sq_nonneg ε]
  have one : -(1 / 2) * log (1 - 4 * ε ^ 2) ≤ 8 / 3 * ε ^ 2 := by linarith [one_sub_inv_le_log_of_pos pos]
  grw [one]
  exact le_of_eq (by ring)

/-- Nothing is assumed. P03 Proposition 13.2 (b). -/
theorem priceClassical : PriceClassical := fun n p Q x ε a a₀ γ A μ ν _ _ _ h0 h1 ha ha₀ hμ hν => by
  have real (a : PMF Bool) : a.real true = a.prob {true} := (PMF.pr_singleton ..).symm
  have quarter : 4 * ε ^ 2 ≤ 1 / 4 := by nlinarith
  have nonneg : 0 ≤ -(1 / 2) * log (1 - 4 * ε ^ 2) := by
    linarith [log_nonpos (x := 1 - 4 * ε ^ 2) (by linarith) (by linarith [sq_nonneg ε])]
  have kl (y : Grid p n) : ((a₀ y).map some).kl ((a y).map some) ≤ .ofReal (-(1 / 2) * log (1 - 4 * ε ^ 2)) := by
    have small := abs_bias_le (x := x) h0 y
    have sq_le : (bias x ε y - 1 / 2) ^ 2 ≤ ε ^ 2 := sq_le_sq' (abs_le.1 small).1 (abs_le.1 small).2
    have log_le := log_le_log (by linarith) (show 1 - 4 * ε ^ 2 ≤ 1 - 4 * (bias x ε y - 1 / 2) ^ 2 by linarith)
    have biased : (a y).real true = 1 / 2 + (bias x ε y - 1 / 2) := by rw [real, ha, add_sub_cancel]
    have fair : (a₀ y).real true = 1 / 2 := by simp [real, ha₀, bias]
    calc _ ≤ (a₀ y).kl (a y) := PMF.kl_map_le _
      _ = _ := kl_bit (small.trans_lt (by linarith)) biased fair
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  rw [PMF.tv_comm]
  calc ν.totalVariation μ ≤ √(Q * (-(1 / 2) * log (1 - 4 * ε ^ 2)) / 2) :=
        tv_le_of_parties (price := fun _ => 1) hν hμ (fun _ => rfl) (fun _ => rfl) (by simp)
          fun _ => tv_le_of_kl (S := askSig _ _) (Q := Q) nonneg kl
    _ ≤ √(8 / 3 * Q * ε ^ 2 / 2) := by grw [neg_log_le quarter]
    _ ≤ _ := by logs

/-! ## The advantage of `a_ε` -/

variable {B : Matrix (Fin n) (Fin n) ℝ} {d : Vec (Fin n)} {τ : ℝ}

private theorem cos_eq_re (j : Fin n → ℤ) : cos (2 * π * ∑ i, (x i * (j i / 2 ^ p) : ℝ)) =
    (ZMod.stdAddChar (∑ i, (x i * j i : ZMod (2 ^ p)))).re := by
  rw [show (∑ i, (x i * j i : ZMod (2 ^ p))) = (∑ i, x i * j i : ℤ) by simp, ZMod.stdAddChar_coe,
    ← Complex.exp_ofReal_mul_I_re]
  simp only [← mul_div_assoc, ← Finset.sum_div]
  congr 2
  push_cast
  ring

private theorem bias_eq_re (y : Grid p n) :
    bias x ε y = 1 / 2 + ε * (ZMod.stdAddChar (∑ i, (x i * y i : ZMod (2 ^ p)))).re := by
  simpa only [bias, Int.cast_natCast, ZMod.natCast_zmod_val] using
    congrArg (1 / 2 + ε * ·) (cos_eq_re (x := x) (p := p) fun i => (y i).val)

private theorem sum_bias {i : Fin n} (hi : (x i : ZMod (2 ^ p)) ≠ 0) :
    (∑ y : Grid p n, bias x ε y) / (2 ^ p) ^ n = 1 / 2 := by
  have bias_eq (y : Grid p n) : bias x ε y = 1 / 2 + ε * (Fourier.ch (fun i => (x i : ZMod (2 ^ p))) y).re :=
    bias_eq_re y
  have cancels : ∑ y : Grid p n, Fourier.ch (fun i => (x i : ZMod (2 ^ p))) y = 0 :=
    AddChar.sum_eq_zero_iff_ne_zero.2 fun trivial =>
      hi (congrFun (Fourier.ch_bijective.injective (trivial.trans Fourier.ch_zero.symm)) i)
  simp only [bias_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum, cancels]
  simp [field]

private theorem abs_sum_sub_round_le (w : Fin n → ℝ) :
    |∑ i, x i * w i - ∑ i, (x i * ((round (2 ^ p * w i) : ℤ) / 2 ^ p) : ℝ)| ≤ (2 ^ p)⁻¹ / 2 * ∑ i, |(x i : ℝ)| := by
  grw [← Finset.sum_sub_distrib, Finset.abs_sum_le_sum_abs, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have scale : w i - (round (2 ^ p * w i) : ℤ) / 2 ^ p = (2 ^ p)⁻¹ * (2 ^ p * w i - round (2 ^ p * w i)) := by
    field_simp
  rw [← mul_sub, abs_mul, mul_comm, scale, abs_mul, abs_of_pos (by positivity), div_eq_mul_one_div]
  gcongr
  exact abs_sub_round _

/-- After Proposition 13.2: the distances in terms of the advantage `δ ≥ ε / 24`; they are `o(1)` for `Q = o(1/δ)`
and `Q = o(1/δ²)`. -/
theorem price_le_adv {δ : ℝ} (h : ε / 24 ≤ δ) :
    1.58 * Q * ε ≤ 1.58 * 24 * (Q * δ) ∧ (0 ≤ δ → 1.16 * ε * √Q ≤ 1.16 * 24 * √(Q * δ ^ 2)) := by
  have le : ε ≤ 24 * δ := by linarith
  refine ⟨?_, fun nonneg => ?_⟩
  · calc 1.58 * Q * ε ≤ 1.58 * Q * (24 * δ) := by gcongr
      _ = _ := by ring
  · calc 1.16 * ε * √Q ≤ 1.16 * (24 * δ) * √Q := by gcongr
      _ = _ := by
        rw [sqrt_mul Q.cast_nonneg, sqrt_sq nonneg]
        ring

variable (hB : IsUnit B.det) (hx : Bᵀ *ᵥ d.ofLp = fun i => (x i : ℝ))
include hB hx

/-- The error that is due to the rounding. -/
private theorem abs_round_le (hε : 0 ≤ ε) (z : Vec (Fin n)) :
    |bias x ε (roundP p (B⁻¹ *ᵥ z.ofLp)) - (1 / 2 + ε * cos (2 * π * inner ℝ d z))| ≤
      ε * (π * (2 ^ p)⁻¹ * ∑ i, |(x i : ℝ)|) := by
  set w := B⁻¹ *ᵥ z.ofLp
  have pairing : inner ℝ d z = ∑ i, x i * w i := by
    change _ = (fun i => (x i : ℝ)) ⬝ᵥ w
    rw [← hx, mulVec_transpose, ← dotProduct_mulVec, mulVec_inv_cancel _ hB,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have lipschitz :=
    abs_cos_sub_cos_le (2 * π * ∑ i, x i * w i) (2 * π * ∑ i, (x i * ((round (2 ^ p * w i) : ℤ) / 2 ^ p) : ℝ))
  grw [← mul_sub, abs_mul, abs_of_pos two_pi_pos, abs_sum_sub_round_le,
    cos_eq_re fun i => round (2 ^ p * w i)] at lipschitz
  rw [pairing, bias_eq_re, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hε, abs_sub_comm]
  simp only [roundP]
  gcongr
  linarith

variable (h0 : d ≠ 0)
include h0

theorem coords_ne_zero : x ≠ 0 := by
  rintro rfl
  have zero : Bᵀ *ᵥ d.ofLp = 0 := hx.trans (funext fun _ => Int.cast_zero)
  exact h0 (by simpa using eq_zero_of_mulVec_eq_zero (by simpa using hB.ne_zero) zero)

/-- If `2^p` divides all coordinates of `x = Bᵀ d`, the bound for the rounding error is at least `1`. -/
private theorem one_le_roundError (hi : ∀ i, (x i : ZMod (2 ^ p)) = 0) : 1 ≤ π * (2 ^ p)⁻¹ * ∑ i, |(x i : ℝ)| := by
  obtain ⟨i, ne⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.1 (coords_ne_zero hB hx h0)
  have dvd : ((2 ^ p : ℕ) : ℤ) ∣ |x i| := (dvd_abs ..).2 ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (hi i))
  have large : (2 ^ p : ℝ) ≤ ∑ i, |(x i : ℝ)| :=
    calc (2 ^ p : ℝ) ≤ |(x i : ℝ)| := mod_cast Int.le_of_dvd (abs_pos.2 ne) dvd
      _ ≤ _ := Finset.single_le_sum (f := fun i => |(x i : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  logs

open MeasureTheory in
/-- Sections 5.1 and 13.2: the advantage is `ε e^(-π τ² ‖d‖²)` up to a rounding error. -/
theorem abs_gridAdv_bias (hε : 0 ≤ ε) :
    |gridAdv B p (bias x ε) τ - ε * exp (-π * τ ^ 2 * ‖d‖ ^ 2)| ≤ ε * (π * (2 ^ p)⁻¹ * ∑ i, |(x i : ℝ)|) := by
  by_cases hi : ∀ i, (x i : ZMod (2 ^ p)) = 0
  · have zero : gridAdv B p (bias x ε) τ = 0 := by simp [gridAdv, bias_eq_re, hi, field]
    have exp_le : exp (-π * τ ^ 2 * ‖d‖ ^ 2) ≤ 1 := by logs [0 ≤ π * τ ^ 2 * ‖d‖ ^ 2]
    rw [zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (exp_le.trans (one_le_roundError hB hx h0 hi)) hε
  obtain ⟨i, hi⟩ := not_forall.1 hi
  have hm := measurable_roundP_inv (p := p) (B := B)
  have int : Integrable (fun z : Vec (Fin n) => bias x ε (roundP p (B⁻¹ *ᵥ z.ofLp))) (gaussianMeasure _ τ) :=
    (Integrable.of_finite (f := bias x ε)).comp_measurable hm
  have int_cos : Integrable (fun z => ε * cos (2 * π * inner ℝ d z)) (gaussianMeasure (Vec (Fin n)) τ) :=
    .const_mul (.of_bound (by fun_prop) 1 (.of_forall fun z => abs_cos_le_one _)) _
  have exact : ∫ z, 1 / 2 + ε * cos (2 * π * inner ℝ d z) ∂gaussianMeasure (Vec (Fin n)) τ =
      1 / 2 + ε * exp (-π * τ ^ 2 * ‖d‖ ^ 2) := by
    rw [integral_add (integrable_const _) int_cos, integral_const_mul, integral_cos_inner]
    simp
  have error := norm_integral_le_of_norm_le_const (μ := gaussianMeasure (Vec (Fin n)) τ)
    (.of_forall fun z => (norm_eq_abs _).trans_le (abs_round_le (p := p) hB hx hε z))
  rw [integral_sub int ((integrable_const _).fun_add int_cos), exact, probReal_univ, mul_one, ← sub_sub] at error
  rw [gridAdv, sum_bias hi, ← abs_of_nonneg (a := ε * exp _) (by positivity)]
  exact (abs_abs_sub_abs_le_abs_sub ..).trans error

omit hB hx h0 in
/-- PAPER. P03 Section 13.2: the advantage after rounding. -/
theorem le_adv_bias (hB : IsUnit B.det) (hx : Bᵀ *ᵥ d.ofLp = fun i => (x i : ℝ)) (h0 : d ≠ 0) (hε : 0 ≤ ε) :
    ε * (exp (-π * τ ^ 2 * ‖d‖ ^ 2) - π * (2 ^ p)⁻¹ * ∑ i, |(x i : ℝ)|) ≤
    adv (latM B) (accFn B p (bias x ε)) τ := by
  rw [adv_accFn hB]
  linarith [(abs_le.1 (abs_gridAdv_bias (p := p) (τ := τ) hB hx h0 hε)).1]

omit hB hx h0 in
/-- PAPER. P03 Section 13.2: for large `p` the advantage is at least `ε/24`. -/
theorem exists_le_adv (hB : IsUnit B.det) (hx : Bᵀ *ᵥ d.ofLp = fun i => (x i : ℝ)) (h0 : d ≠ 0) (hτ : 0 < τ)
    (h1 : τ * ‖d‖ ≤ 1) :
    ∃ p₀, ∀ p ≥ p₀, ∀ ε ≥ 0, ε / 24 ≤ adv (latM B) (accFn B p (bias x ε)) τ := by
  have large : 1 / 24 < exp (-π * τ ^ 2 * ‖d‖ ^ 2) := by logs [π * τ ^ 2 * ‖d‖ ^ 2 ≤ π]
  have lim : Filter.Tendsto (fun p : ℕ => π * (2 ^ p)⁻¹ * ∑ i, |(x i : ℝ)|) Filter.atTop (nhds 0) := by
    have inv := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
    simpa using (inv.const_mul π).mul_const (∑ i, |(x i : ℝ)|)
  obtain ⟨p₀, small⟩ := Filter.eventually_atTop.1 (lim.eventually (gt_mem_nhds (sub_pos.2 large)))
  refine ⟨p₀, fun p hp ε hε => le_trans ?_ (le_adv_bias hB hx h0 hε)⟩
  nlinarith [small p hp]

end QL.P03
