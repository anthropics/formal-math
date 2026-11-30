/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Short.Tactic
public import QL.Text.Alg.Ask.Task
public import QL.Quantum.Ops.Poly

/-! # Quantum algorithms execute uniform circuits (P01 Definition A.8) -/

public section

namespace QL

open scoped ENNReal

/-- Run a circuit on fresh qubits and measure them all. -/
@[expose, reducible] def circSig : Interface := ⟨Job, fun _ => List Bool⟩

@[instance_reducible] instance : InterfaceCode circSig := ⟨Job.raw, fun _ => inferInstanceAs (Enc (List Bool))⟩

/-- Whatever is measured: not more bits than wires. -/
@[expose] def circAns : AllowedAnswers circSig := fun J l => l.length ≤ J.w

/-- Born's rule. -/
@[expose] def circLaws : Laws circSig := fun J => {J.law}

theorem Job.length_of_law {J : Job} {l : List Bool} (h : J.law l ≠ 0) : l.length = J.w := by
  obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  simp

theorem circAns_of_laws (J l) (h : circLaws.ans J l) : circAns J l := by
  obtain ⟨_, rfl, h⟩ := h; exact (Job.length_of_law h).le

variable {Y : Type}

/-- All circuits are well formed. -/
@[expose] def Job.WF (J : Job) : Prop := ∀ g ∈ J.gates, g.WF

/-- Execute the circuit on fresh qubits and read the output off the outcome. -/
@[expose] def Job.run (J : Job) (out : List Bool → Y) : Alg circSig Y := .bind (.ask J) fun l => .pure (out l)

theorem Job.wp_run (J : Job) (out : List Bool → Y) (p τ) (f : Y → ℝ≥0∞) :
    (J.run out).wp (circLaws.fn p) τ f = p J + ∑' y, J.law.map out y * f y :=
  Alg.wp_ask_map (S := circSig) (O := Job.law) J out p τ f

theorem Job.asks_run {J : Job} {out : List Bool → Y} {ans ok} (h : ok J) : (J.run out).Asks ans ok :=
  .bind (.ask h) fun _ _ => .pure

theorem Feas.run' {Γ : Ctx} {pace : Pace} {Y : Γ.ι → Type} [∀ i, Enc (Y i)] {J : Γ.ι → Job}
    {out : ∀ i, List Bool → Y i}
    (hJ : Poly Γ J) (hw : PBd Γ fun i => (J i).w)
    (ho : Poly (Γ.ext (fun _ => List Bool) fun _ _ => True) fun p => out p.1 p.2.1) :
    Feas Γ (fun _ => circAns) fun i => (J i).run (out i) :=
  .bind (.ask hJ (.length_le hw)) (.pure (ho.extMono fun _ _ _ => trivial))

theorem Feas.run {Γ : Ctx} {pace : Pace} {Y : Γ.ι → Type} [∀ i, Enc (Y i)] {J : Γ.ι → Job}
    {out : ∀ i, List Bool → Y i}
    (hJ : Poly Γ J) (ho : Poly (Γ.ext (fun _ => List Bool) fun _ _ => True) fun p => out p.1 p.2.1) :
    Feas Γ (fun _ => circAns) fun i => (J i).run (out i) :=
  .run' hJ (PolyU.bd (n := fun i => (J i).w) (PolyT.hd hJ)) ho

/-- Hadamard gates on `n` qubits. -/
@[expose] def coinJob (n : ℕ) : Job := ⟨n, (List.finRange n).map .h⟩

/-- `n` random bits. -/
@[expose] def toss (n : ℕ) : Alg circSig (Fin n → Bool) := (coinJob n).run fun l i => l.getD i false

theorem wf_coinJob [Phase] (n : ℕ) : Circ.WF (coinJob n).gates :=
  List.forall_mem_map.2 fun _ _ => trivial

open Matrix in
theorem gatesOp_h {ι : Type} [Fintype ι] [DecidableEq ι] {l : List ι} (hl : l.Nodup) {ψ : (ι → Bool) → ℂ}
    (hψ : ∀ y, ∀ i ∈ l, y i = true → ψ y = 0) (y : ι → Bool) :
    (gatesOp (l.map .h) *ᵥ ψ) y = (√2 : ℂ)⁻¹ ^ l.length * ψ fun j => if j ∈ l then false else y j := by
  induction l generalizing ψ with
  | nil => simp
  | cons i l ih =>
    have e (y) : ((Gate.h i).op *ᵥ ψ) y = (√2 : ℂ)⁻¹ * ψ (Function.update y i false) := by
      rw [Gate.op_h_mulVec, hψ (Function.update y i true) i (by simp) (by simp)]; simp
    rw [List.nodup_cons] at hl
    rw [List.map_cons, gatesOp_cons, ← mulVec_mulVec, ih hl.2 fun y j hj hy => ?_, e, List.length_cons, pow_succ,
      mul_assoc]
    · congr 3
      funext j
      grind
    · rw [e, hψ _ j (by simp [hj]) (by grind), mul_zero]

theorem law_coinJob (n : ℕ) :
    (coinJob n).law.map (fun l (i : Fin n) => l.getD i false) = PMF.uniformOfFintype (Fin n → Bool) := by
  have e (y) : ‖(gatesOp ((List.finRange n).map .h)).mulVec (Ket.ket fun _ => false) y‖ ^ 2 = (2 ^ n : ℝ)⁻¹ := by
    rw [gatesOp_h (List.nodup_finRange n) fun y i _ h => Pi.single_eq_of_ne (by rintro rfl; cases h) _]
    simp [pow_right_comm _ n]
  change ((gatesLaw ((List.finRange n).map .h)).map List.ofFn).map _ = _
  rw [PMF.map_comp, (funext fun x => funext fun i => by simp :
    (fun l (i : Fin n) => l.getD i false) ∘ List.ofFn = id), PMF.map_id]
  refine PMF.ext_real fun y => ?_
  rw [gatesLaw, Ket.born_real (by simp only [Crypto.Quantum.nsq, e]; simp), e]
  simp [PMF.real]

theorem poly_coinJob {Γ : Ctx} {n : Γ.ι → ℕ} (hn : PolyU Γ n) : Poly Γ fun i => coinJob (n i) := by
  refine PolyT.congr (hn.mk (hn.un_range.list_map (f := fun _ => Gate.h) (Poly.gate_h .var))) fun i => ?_
  refine .trans (congrArg (fun l : Circ UnaryNumber => enc (UnaryNumber.mk (n i), l)) ?_)
    (Job.raw_eq (coinJob (n i))).symm
  simp [coinJob, Circ.on, ← List.map_coe_finRange_eq_range, Gate.map]

theorem poly_coinBits {Γ : Ctx} {n : Γ.ι → ℕ} (hn : PolyU Γ n) :
    Poly (Γ.all fun _ => List Bool) fun p (j : Fin (n p.1)) => p.2.1.getD j false :=
  .lam (.fin hn.weaken) (((Poly.var.weaken.list_getElem?_un (Poly.var.un_fin_val hn.bd.weaken⁺)).option_getD
    (.const false)).congr fun _ => (List.getD_eq_getElem?_getD ..).symm)

@[poly] theorem Feas.toss {Γ : Ctx} {pace : Pace} {n : Γ.ι → ℕ} (hn : PolyU Γ n) :
    Feas Γ (fun _ => circAns) fun i => toss (n i) := .run' (poly_coinJob hn) hn.bd (poly_coinBits hn)

/-! ## Calls that are answered by circuits; coins from circuits -/

open Alg

variable {S : Interface} {J : S.Query → Job} {out : ∀ q, List Bool → S.Answer q}

theorem Job.sure_run {Y : Type} {J : Job} {out : List Bool → Y} {P} (h : ∀ l, l.length ≤ J.w → P (out l)) :
    (J.run out).Sure circAns P := fun _ ⟨l, o, e⟩ => e ▸ h l o

/-- The calls are answered by circuits whose read-outs have laws in `L`. -/
theorem StandsFor.run {ans : AllowedAnswers S} {L : Laws S} {ok} (hL : ∀ q a, L.ans q a → ans q a)
    (sure : ∀ q l, l.length ≤ (J q).w → ans q (out q l)) (law : ∀ q, ok q → (J q).law.map (out q) ∈ L q) :
    StandsFor circAns circLaws (fun q => (J q).run (out q)) ans L ok :=
  ⟨hL, fun q => Job.sure_run (sure q), fun q o _ => (Job.wp_run ..).trans_le (Laws.le_fn (p := 0) (law q o))⟩

/-- Fair bits from Hadamard gates. -/
theorem StandsFor.toss {ok} : StandsFor (S := coinSig) circAns circLaws toss ⊤ Laws.fair ok :=
  run (fun _ _ _ => trivial) (fun _ _ _ => trivial) fun n _ => law_coinJob n

end QL
