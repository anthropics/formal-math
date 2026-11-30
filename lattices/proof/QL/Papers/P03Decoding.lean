/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P03
public import PaperDefs.Common.Circuits
public import QLStatement.Base.Machine.Run
public import QLStatement.Base.Math.Measure
public import QLStatement.Base.Model.Quantum
import QL.Algo.Lattice.Data.Basis
import QL.P03.PartOne.Classical
import QL.Given.Programs.Bridge
import QL.Quantum.Built.Formats
import QL.Close.Short.FP
public import PaperDetails.Common.Code

/-! # Paper 3, Theorem 5.1: the minimal statement follows from the end theorem -/

public section

namespace QL.P03

open QL.Common Crypto Real
open Euclid (dual)

variable {𝒢 : GateSet} {X Y : Type} [Enc X] [Enc Y] {n p k c C u : ℕ} {D : QuantumCircuit 𝒢.Gate}

/-- The product of the number of runs and the time for one run is a polynomial of degree `C`. -/
private theorem runsDistinguisher {P : Runner} {x : X} {Φ Ψ : PMF (Option Y) → Prop}
    (h : P.Runs (n := n) (p := p) (u ^ c) x (circuitAnswer D (digits p)) Φ) (hu : 1 ≤ u)
    (hC : c + 1 + (P.d + 2) * P.P.timeExponent ≤ C) (imp : ∀ μ, Φ μ → Ψ μ) :
    RunsDistinguisher P.P.prog P.d C u x n p D Ψ := by
  have time : (u ^ c + 1) * (bitSize x + (bitSize x + 2) ^ P.d + 2) ^ P.P.timeExponent ≤
      (bitSize x + u + p + 2) ^ C := by
    set s := bitSize x + u + p + 2
    have two : 2 ≤ s := by omega
    have runs : u ^ c + 1 ≤ s ^ (c + 1) := by
      have power : u ^ c ≤ s ^ c := Nat.pow_le_pow_left (by omega) c
      have positive : 1 ≤ s ^ c := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ]
      nlinarith
    have each : bitSize x + (bitSize x + 2) ^ P.d + 2 ≤ s ^ (P.d + 2) := by
      have words : (bitSize x + 2) ^ P.d ≤ s ^ (P.d + 1) := by gcongr <;> omega
      have input : bitSize x + 2 ≤ s ^ (P.d + 1) := (Nat.le_self_pow (by omega) s).trans' (by omega)
      rw [pow_succ]
      nlinarith
    calc _ ≤ s ^ (c + 1) * (s ^ (P.d + 2)) ^ P.P.timeExponent := by gcongr
      _ ≤ s ^ C := by rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right (by omega) hC
  obtain ⟨⟨halts, -⟩, laws⟩ := h.2 _ time
  refine ⟨halts, fun K obeys => ?_⟩
  obtain ⟨few, μ, good, law⟩ := laws K obeys
  exact ⟨Tape.prob_eq_one_of_imp few fun _ le => le.trans (Nat.pow_le_pow_right hu (by omega)), μ, imp μ good, law⟩

/-- Only the string of the input matters. -/
private theorem RunsDistinguisher.of_enc {X' : Type} [Enc X'] {Q : OracleProgram} {e : ℕ} {x : X} {x' : X'}
    {Φ : PMF (Option Y) → Prop} (h : RunsDistinguisher Q e C u x n p D Φ) (same : enc x = enc x') :
    RunsDistinguisher Q e C u x' n p D Φ :=
  show RunsDistinguisher Q e C u (enc x') n p D Φ from same ▸ h

private theorem Position.isDenseSublattice {B : RatMatrix n n} {τ δ κ : ℝ} {S : RatMatrix n k} {Γ : RatMatrix k k}
    {a : (Fin n → ZMod (2 ^ p)) → PMF Bool} (h : Position B τ δ κ a S Γ) : IsDenseSublattice B a τ δ κ S Γ := by
  obtain ⟨_, sum, weight⟩ := h.weight
  have saturated : IsSaturated (latticeOf S) (dual (latticeOf B)) :=
    ⟨fun x hx => (h.primitive.le hx).1, fun x hx span => h.primitive.ge ⟨hx, span⟩⟩
  have lattice := isLat_latP S
  have ne : latticeOf S ≠ ⊥ := lattice.rk_eq_zero_iff.not.1 (h.basis.rk_latP.trans_ne (Nat.ne_zero_of_lt h.one_le))
  have det := (lattice.nd_le_iff_pow ne (lattice.nd_pos.trans_le h.nd) le_rfl).1.1 h.nd
  rw [pow_one, mul_one, ← pow_mul, h.basis.rk_latP, h.basis.covol_sq] at det
  exact ⟨h.one_le, h.basis, saturated, h.posDef, h.dominates, h.det, det,
    weight.trans_eq (congrArg _ sum.tsum_eq.symm)⟩

private theorem Decodes.decodesUntold {P : Runner} {B : RatMatrix n n} {τ κ : ℝ} {S : RatMatrix n k}
    {w : List Bool} {h : ℕ} (decodes : Decodes P (u ^ c) h B τ κ (p := p) (circuitAnswer D (digits p)) S w) (hu : 1 ≤ u)
    (hC : c + 1 + (P.d + 2) * P.P.timeExponent ≤ C) : DecodesUntold P.P.prog P.d C u B p D (τ / κ) S w h :=
  fun σ2 pos small l mem ap measurable near =>
    have ⟨fail, runs, mean⟩ := decodes σ2 pos small l mem ap measurable near
    ⟨fail, fun x => runsDistinguisher (runs x) hu hC fun _ => id, mean⟩

/-- One deterministic program computes what `H` returns. -/
private theorem exists_dtime (H : PolyOracleProgram) :
    ∃ V, ∀ (w : List Bool) (h : ℕ), H.Maps 0 w h → ∃ T, DeterministicTime V w T (· = h) := by
  let string (z : {z : List Bool × ℕ // H.Maps 0 z.1 z.2}) := z.1.1
  have told := (maps_iff_fp (u := fun _ => 0) (x := string) (f := (·.1.2))).1 ⟨H, (·.2)⟩
  have given : Poly (.given string) string := .given
  obtain ⟨V, c, computes⟩ := Poly.fp (x := string) (told.poly.le (Poly.le_given (φ := id) ((Poly.const _).mk given)))
  exact ⟨V, fun w h maps => ⟨_, Common.dtime_of_fpBy computes ⟨(w, h), maps⟩⟩⟩

/-- The two claims on `κ`. -/
private theorem kappa_spec {K H P₁ P₂} (classical : Classical kappa K H P₁ P₂ c) (le : c ≤ C) :
    (∀ n δ, 1 ≤ n → 0 < δ → δ ≤ 1 → kappa n δ ≤ C * log (2 * n / δ)) ∧
    FP (fun z : {z : ℕ × ℚ // 1 ≤ z.1 ∧ 0 < z.2 ∧ z.2 ≤ 1} => (unary z.1.1, z.1.2)) fun z => kappa z.1.1 z.1.2 := by
  refine ⟨fun n δ hn hδ hδ' => ?_, ?_⟩
  · have bound := (classical.kappa n δ hn hδ hδ').1
    have nonneg : 0 ≤ log (2 * n / δ) := (Range.log_two_le_ell ⟨hn, hδ, hδ'⟩).trans' (log_pos one_lt_two).le
    exact bound.trans (by gcongr)
  · have told := (maps_iff_fp (ι := {z : ℕ × ℚ // 1 ≤ z.1 ∧ 0 < z.2 ∧ z.2 ≤ 1}) (u := (·.1.1)) (x := (·.1))
      (f := fun z => kappa z.1.1 z.1.2)).1 ⟨K, fun z => (classical.kappa _ _ z.2.1 z.2.2.1 z.2.2.2).2⟩
    have given := Poly.given (x := fun z : {z : ℕ × ℚ // 1 ≤ z.1 ∧ 0 < z.2 ∧ z.2 ≤ 1} => (unary z.1.1, z.1.2))
    have rank := given.fst.of_enc fun z => enc_unary z.1.1
    exact Poly.fp (told.poly.le (Poly.le_given (φ := id) (rank.mk ((PolyU.toPoly rank).mk given.snd))))

theorem theorem_5_1 : Theorem_5_1 := by
  obtain ⟨_, _, _, _, c, classical⟩ := exists_classical
  obtain ⟨H, P₁, P₂, c', -, runs⟩ := exists_classical_told
  obtain ⟨V, computes⟩ := exists_dtime H
  obtain ⟨small, computed⟩ := kappa_spec classical (le_max_left c c')
  refine ⟨kappa, V, P₁, P₂, max c c', small, computed, fun n p B τ2 δ ε a hn hB hτ hδ hδ' hε hε' => ?_⟩
  refine (runs n p B τ2 δ ε a hn hB hτ hδ hδ' hε hε' _ (le_max_right ..)).imp fun μ ⟨inTime, success⟩ =>
    ⟨inTime, fun advantage => (success advantage).trans (μ.pr_mono ?_)⟩
  rintro _ ⟨d | ⟨k, S, Γ, w⟩, rfl, good⟩
  · exact ⟨_, rfl, good⟩
  · obtain ⟨position, h, maps, small, decodes⟩ := good
    exact ⟨_, rfl, position.isDenseSublattice, h, computes w h maps, small, decodes⟩

theorem theorem_5_1_detailed : Theorem_5_1_detailed := by
  obtain ⟨K, H, s₁, s₂, c, classical⟩ := exists_classical
  set P₁ := Runner.ofSource s₁
  set P₂ := Runner.ofSource s₂
  obtain ⟨V, computes⟩ := exists_dtime H.oalg
  let C := c + 1 + (P₁.d + 2) * P₁.P.timeExponent + (P₂.d + 2) * P₂.P.timeExponent
  have le : c ≤ C := by omega
  refine ⟨kappa, V, P₁.P.prog, P₂.P.prog, P₁.d, P₂.d, C, (kappa_spec classical le).1, (kappa_spec classical le).2,
    fun 𝒢 _ n p B τ2 δ ε D hn _ hB hτ hδ hδ' hε hε' _ => ?_⟩
  intro u
  have hu : 1 ≤ u := hn.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  have first : c + 1 + (P₁.d + 2) * P₁.P.timeExponent ≤ C := Nat.le_add_right ..
  have second : c + 1 + (P₂.d + 2) * P₂.P.timeExponent ≤ C := by omega
  have runs := classical.main n p B τ2 δ ε (circuitAnswer D (digits p)) hn hB hτ hδ hδ' hε hε'
  have same : enc (B, τ2, δ, ε, UnaryNumber.mk p) = enc (B, τ2, δ, ε, unary p) :=
    congrArg (fun v : BinaryTree => enc (B, τ2, δ, ε, v)) (enc_unary p).symm
  refine (runsDistinguisher runs hu first fun μ ⟨inTime, success⟩ => ?_).of_enc same
  refine ⟨fun k S Γ w possible D' σ2 x _ => runsDistinguisher (inTime k S Γ w possible _ σ2 x) hu second fun _ => id,
    fun advantage => (success advantage).trans (μ.pr_mono fun o good => ?_)⟩
  rcases o with _ | _ | d | ⟨k, S, Γ, w⟩
  exacts [good, good, good, have ⟨position, h, maps, small, decodes⟩ := good
    ⟨position.isDenseSublattice, h, computes w h maps, small.trans (Nat.pow_le_pow_right (by omega) le),
      decodes.decodesUntold hu second⟩]

/-- There are oracles on words of the given length, so that something is said of the output. The hypotheses on the
distinguisher are met in `QL/Papers/P03One`. -/
example {P : OracleProgram} {e : ℕ} {x : X} : ¬RunsDistinguisher (Y := Y) P e C u x n p D ⊥ := fun ⟨_, runs⟩ =>
  have ⟨K, obeys⟩ := RandomFunction.exists_obeys (fun y => (circuitAnswer D (digits p) y).map some) _
  have ⟨_, _, impossible, _⟩ := runs K obeys
  impossible

end QL.P03
