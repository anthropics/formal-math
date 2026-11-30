/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Long.Closings.Trials
public import QL.Quantum.Long.Closings.Given
import QL.Quantum.Staged.Long.Run
import QL.Quantum.Staged.Long.CTrial
public import QL.P01.LongCircuits.Trials
public import QL.P01.LongCircuits.Parameters
public import QL.Data.Read.Decode
public import QLStatement.P01.Text.One.Inputs

/-! # Circuits that depend on a rank, a bound `β` and a few further parameters, and take an input

The circuit for the parameters is executed on a given input; its operations serve every input. -/

public section

namespace QL.IntLat

open Long Sieve F2 Decoder
open scoped Function

section
variable {r β : ℕ} {R : ℚ}

instance : Enc.Injective (UnitsData r β R) :=
  ⟨fun ⟨G, W, _, _, _⟩ ⟨G', W', _, _, _⟩ e => by cases Enc.Injective.inj (a₁ := (G, W)) (a₂ := (G', W')) e; rfl⟩

instance : Enc.Injective (DecoderData r β R) :=
  ⟨fun ⟨G, W, t, _, _, _⟩ ⟨G', W', t', _, _, _⟩ e => by
    cases Enc.Injective.inj (a₁ := (G, W, t)) (a₂ := (G', W', t')) e
    rfl⟩

theorem UnitsData.input (x : UnitsData r β R) (hr : 1 ≤ r) (le : r ≤ β) (hR : 2 ≤ R) (bits : leafCount R ≤ β) :
    UnitsInput β R x.G x.W :=
  ⟨hr, le, hR, bits, x.bits, x.form, x.short⟩

theorem DecoderData.input (x : DecoderData r β) (hr : 1 ≤ r) (le : r ≤ β) : Input β x.G x.W x.t :=
  ⟨hr, le, x.bits, x.form, x.short⟩

end

variable {α : Type} [Enc α] [Enc.Injective α] {ok : α → ℕ → Prop} {X Y : Par ok → Type} [∀ i, Enc (X i)]
  [∀ i, Enc.Injective (X i)] [∀ i, Enc (Y i)] [∀ i, Dec (Y i)] {N : Par ok → ℕ} {R : ∀ i, X i → Trial (Y i)}
  (circuit : CTrial (holding X) N N fun j => R j.1 j.2.1) (read : PolyDec (holding X).all fun j => Y j.1)
  {Γ : Ctx} {par : Γ.ι → Par ok} (hr : PolyU Γ fun i => (par i).r) (hβ : PolyU Γ fun i => (par i).β)
  (hp : Poly Γ fun i => (par i).p) {x : ∀ i, X (par i)} (hx : Poly Γ x)
include circuit read hr hβ hp hx

omit [Enc.Injective α] in
/-- The circuit for the parameters `par i` is executed on the input `x i`. -/
theorem exists_runsOn : ∃ (J : Γ.ι → Stream) (out : ∀ i, List Bool → Y (par i)),
    Feas Γ (fun _ => runAns) (fun i => (J i).run (out i)) ∧
    Sized Γ (fun i => N (par i)) (fun i => N (par i)) (fun i => (J i).run (out i)) ∧
    Small Γ (fun i => Y (par i)) (fun i => (R (par i) (x i)).Occurs) ∧
    ∃ τ, ∀ i,
      (J i).RunsUnder τ (out i) (.of (UnaryNumber.mk (par i).r, UnaryNumber.mk (par i).β, (par i).p) (R (par i))
        (x i)) :=
  have told := le_ranked hr hβ hp
  have ⟨J, out, feas, sized, runs⟩ :=
    CTrial.run_input (f := fun _ y => y) (dec := fun _ => dec) circuit read (fun _ => dec_enc) told hx
  ⟨J, out, feas, sized, circuit.small.le (told.cut hx fun _ => trivial), runs⟩

/-- ONE program does so and writes the output `a` as `w e i a`, with `β^e` words for an entry. -/
theorem exists_writesOnInput {ps input} (o : Opens Γ ps input) {S : Γ.ι → ℝ}
    (size : Gauge Γ (fun i => N (par i) + 1) S (Eq on par)) {μ : ∀ i, PMF (Y (par i))}
    (law : ∀ i, (R (par i) (x i)).HasLaw (μ i))
    {r c : ℕ → Γ.ι → ℕ} {w : ∀ e i, Y (par i) → Matrix (Fin (r e i)) (Fin (c e i)) ℤ}
    (hw : Printable Γ (fun i => (· ∈ (μ i).support)) w) :
    ∃ᵈ (P : Source) (C : ℕ) (e : ℕ), ∃ plans, ∀ i, WritesOnInput P.prog (ps i) (input i) (Γ.sz i ^ e) plans
      ((InputTrial.of (UnaryNumber.mk (par i).r, UnaryNumber.mk (par i).β, (par i).p) (R (par i)) (x i)).map (w e i)) ∧
      ∀ C' ≥ C, Within P.prog (ps i) (input i) (S i * Γ.sz i ^ C') (S i * Γ.sz i ^ C')
        (RendersLaw (k := Γ.sz i ^ e) (μ i) (w e i)) := by
  obtain ⟨J, out, feas, sized, small, _, runs⟩ := exists_runsOn circuit read hr hβ hp hx
  replace small := small.mono fun i _ occurs => (law i).mem_support.1 occurs
  obtain ⟨e, fit⟩ := o.exists_prints hw small
  obtain ⟨P, C, H⟩ := o.runsOn (fun _ => le_rfl) size size feas sized runs
    (fun i i' => Par.eq_of_range (X := X (par i)) (X' := X (par i')) (x i)) law small (o.un_pow e) (o.one_le_pow e)
    (hw.rows e) (hw.cols e) (hw.poly e) fun i a ha => (fit e le_rfl i a ha).2
  exact ⟨P, C, e, H⟩

omit hr hβ hp hx in
/-- The same for a written input `y i`, from which `w i` is prepared, and a written output. -/
theorem exists_circuitGiven {ι : Type} {V : ι → Type} [∀ i, Enc (V i)] {y : ∀ i, V i} [∀ i, Enc.Injective (Y i)]
    {w} (ready : Program.Ready y w) {par : ι → Par ok} (hr : PolyU ((Ctx.given y).on w) fun i => (par i).r)
    (hβ : PolyU ((Ctx.given y).on w) fun i => (par i).β) (hp : Poly ((Ctx.given y).on w) fun i => (par i).p)
    {x : ∀ i, X (par i)} (hx : Poly ((Ctx.given y).on w) x) {S : ι → ℝ}
    (size : Gauge ((Ctx.given y).on w) (fun i => N (par i) + 1) S (Eq on par)) {μ : ∀ i, PMF (Y (par i))}
    (law : ∀ i, (R (par i) (x i)).HasLaw (μ i)) : ∃ᵈ (P : Source) (C : ℕ), ∃ plans, ∀ i, ∀ C' ≥ C,
      Program.CircuitGiven P.prog plans (y i) {.of (UnaryNumber.mk (par i).r, UnaryNumber.mk (par i).β, (par i).p)
        (R (par i)) (x i)}
        (S i * · ^ C') (S i * · ^ C') (· = (μ i).map some) :=
  have ⟨_, _, feas, sized, small, _, runs⟩ := exists_runsOn circuit read hr hβ hp hx
  Program.exists_runsCircuit ready size size (fun _ => le_rfl) feas sized runs
    (fun i i' => Par.eq_of_range (X := X (par i)) (X' := X (par i')) (x i)) law
    (small.mono fun i _ occurs => (law i).mem_support.1 occurs)

end QL.IntLat
