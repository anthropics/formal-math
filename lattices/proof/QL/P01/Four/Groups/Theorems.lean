/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Four.Groups.Prepared
import QL.P01.Adjoint.Poly.Series
import QL.Quantum.Staged.Long.CTrial
public import QL.P01.Stab.Sieve
public import QL.P01.Four.Groups.Rows
public import QL.P01.Four.Stage.Apx
public import QL.P01.Adjoint.Poly.Adapted
public import QL.P01.Adjoint.Chains.Series
import QL.P01.Four.Stage.PolyStage

/-! # Stabilizers in `Γ(2𝔯)` (Theorem 37.13) -/

public section

namespace QL.Four

open Sieve F2 Stab Pair
open scoped Pointwise

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {c b κ : ℕ} {S : Matrix ι ι ℚ} {L N : Submodule ℤ (ι → ℚ)}
  {Ω : EndStr ι} {x : Fin c → Matrix ι ι ℚ} {x' : Fin b → Matrix ι ι ℚ} (h : Rows S L N Ω κ x x')

include h in
theorem Rows.len : κ * (c + b) - (c + b) = κ * (c + b) - dimTwo (rr L N Ω) ((2 : ℤ) • rr L N Ω) := by
  simp [h.adapted.dimTwo_eq]

/-- The strings of Definition 35.4 for the basis of Definition 37.1. -/
@[expose] noncomputable def Rows.code : GamTwo L N Ω κ ≃ V (κ * (c + b) - (c + b)) := h.setup.code h.adapted h.len

/-- Proof of Theorem 37.13, Step 4: the string consists of bits of the argument and of zeros. -/
private theorem Rows.code_elt {a : Fin (c + b) → ℕ} (ha : ∀ t, 2 ∣ a t) :
    h.code (elt L N Ω κ x x' a) = coordBits κ (fun _ => 2) _ fun t => a t := by
  rw [← h.adapted.intSolve_latticePoint fun t => a t]
  simp only [latticePoint_apply, natCast_zsmul]
  refine h.setup.code_of _ _ (sum_mem fun t _ => ?_)
  obtain ⟨a, e⟩ := ha t
  rw [e, mul_comm, mul_smul]
  exact nsmul_mem (h.adapted.smul_mem t) _

end

/-- The circuit of Theorem 37.13 applies `Prep` exactly `prepCount₂ c b d κ` times, whatever the outcomes are. -/
theorem copies_stabilizer {c b d n κ : ℕ} (hκ : 7 ≤ κ) {G : ZMod 2 → Staged Spare Spare} {ε : ℝ} (hG : IsGate G ε)
    (S : Strings n) (elt : (Fin (c + b) → ℕ) → V n) {Λ : Type} [Enc Λ] {U : Action (V n) Λ} {prep : Staged Unit Λ}
    (plain : prep.count prepName = 0) (plain' : ∀ g, (U g).count prepName = 0) :
    (stabilizer G S elt d κ U prep).circuit.Applies prepName (prepCount₂ c b d κ) (prepCount₂ c b d κ) := by
  have copies := S.copies_find (ℓ := κ - 1) (μ := fun _ => c + b) (fun j => window elt 0 (c + b) (j + 1))
    (fun l => repeats_preparation (S := S) (elt := elt) (hG.transforms (d := d)).plain hκ (Nat.le_add_left 2 l))
    (applies_embedded plain plain')
  simpa only [prepCount₂, stabilizer, muBar_const hκ, muBelow_const] using copies

variable {Q : QCtx} {c b d κ : Q.par.ι → ℕ} {ι : Q.all.ι → Type} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
  [∀ j, Enumeration (ι j)] [∀ j, Enc (ι j)] [∀ j, Enc.Injective (ι j)] {S : ∀ j, Matrix (ι j) (ι j) ℚ}
  {L N : ∀ j, Submodule ℤ (ι j → ℚ)} {Ω : ∀ j, EndStr (ι j)} {x : ∀ j, Fin (c (Q.π j)) → Matrix (ι j) (ι j) ℚ}
  {x' : ∀ j, Fin (b (Q.π j)) → Matrix (ι j) (ι j) ℚ}
  (h : ∀ j, Rows (S j) (L j) (N j) (Ω j) (κ (Q.π j)) (x j) (x' j)) (hc : PolyU Q.par c) (hb : PolyU Q.par b)
  (hd : PolyU Q.par d) (hκ : PolyU Q.par κ)

include hc hb hκ in
/-- The strings are computed with as matrices, in time `poly(T)`. -/
theorem coded_rows (hx : Poly Q.all x) (hx' : Poly Q.all x') (low : Low Q.all fun j => flat (Fin.append (x j) (x' j)))
    (h0 : Poly Q.all fun j => (0 : Matrix (ι j) (ι j) ℚ)) (hQ : Q.Ok) :
    Stab.Coded Q (n := fun i => κ i * (c i + b i) - (c i + b i)) fun j => (h j).code :=
  have hD := hc.un_add hb
  coded_code (D := fun i => c i + b i) (x := fun j => Fin.append (x j) (x' j)) (ε := fun _ _ => 2)
    (fun j => (h j).setup) (fun j => (h j).adapted) _ hQ h0 hκ hD ((hκ.un_mul hD).un_sub hD) (hx.fin_append hx')
    (.fun_const (.fin (hQ.poly hD)) (.const 2)) low

omit [∀ j, Enumeration (ι j)] [∀ j, Enc (ι j)] [∀ j, Enc.Injective (ι j)]

variable (coded : Stab.Coded Q (n := fun i => κ i * (c i + b i) - (c i + b i)) fun j => (h j).code)
include hc hb hd hκ coded

variable [Extra] [Sockets] [Sixteenth] [Sixteenth.Ok]

omit [Sockets] in
/-- The algorithms and circuits that Theorem 37.13 is given. -/
private theorem given : Given Q (d := d) (n := fun i => κ i * (c i + b i) - (c i + b i)) κ (fun j => (h j).code)
    (fun j => elt (L j) (N j) (Ω j) (κ (Q.π j)) (x j) (x' j))
    fun j => fourierS (Sixteenth.gate (gateBits (c (Q.π j)) (b (Q.π j)) (d (Q.π j)) (κ (Q.π j)))) _ _ := by
  have hQ := coded.ok
  have dim := hQ.poly (hc.un_add hb)
  have bits : PolyU Q.par fun i => gateBits (c i) (b i) (d i) (κ i) := by poly [gateBits, hh, wW, n₀]
  have factors := (PolyEnum.regs hc hb hd).prod .bit
  refine ⟨coded, hc, hb, hd, hκ, ByBits.reg_anc _, ByBits.poly_anc_zero, ?_,
    (QStg.fourierS hQ (factors.prod (.fin hc)) bits (factors.prod (.fin hb)) :)⟩
  exact (Poly.coordBits (hQ.poly hκ).weaken (.fun_const (.fin dim.weaken) (.const 2)) (hQ.poly coded.len).weaken
    (by poly)).congr fun p => ((h _).code_elt fun t => (p.2.2 t).1).symm

/-- Theorem 37.13 and the paragraph after its proof, as 37.14 uses them; `Four.StabilizerCircuit` is read off this. The
size is stated for the circuit with what stands for the gate `diag(1, 1, 1, exp(2πi/16))` (`Sixteenth`, which may be the
gate itself), the number of applications of `Prep` and the output also for the circuit with the gate. The series is that
of Definition 35.4 (`Rows.window_eq`). The hypothesis `core` repeats for the parameters that `μ_c, μ_b ≥ 1`. -/
theorem sieve₂ [Extra.Had] (hQ : Q.Fine) (pos : ∀ i, 7 ≤ κ i ∧ 1 ≤ d i) (core : ∀ i, 1 ≤ c i ∧ 1 ≤ b i)
    {Λ : Q.all.ι → Type}
    [∀ j, Enc (Λ j)] [∀ j, Enc.Injective (Λ j)]
    {U : ∀ j, Action (V (κ (Q.π j) * (c (Q.π j) + b (Q.π j)) - (c (Q.π j) + b (Q.π j)))) (Λ j)}
    {prep : ∀ j, Staged Unit (Λ j)} {ε₁ : Q.all.ι → ℝ} (source : Source Q
      (n := fun i => κ i * (c i + b i) - (c i + b i)) (fun j => (h j).code) U prep (fun j => (h j).H) ε₁) :
    let R j (G : ZMod 2 → Staged Spare Spare) := stabilizer G (.of (h j).code)
      (fun a : Fin (c (Q.π j) + b (Q.π j)) → ℕ => coordBits (κ (Q.π j)) (fun _ => 2) _ fun t => a t) (d (Q.π j))
      (κ (Q.π j)) (U j) (prep j)
    let printed j := R j (phaseGate Spare)
    let compiled j := R j (Sixteenth.gate (gateBits (c (Q.π j)) (b (Q.π j)) (d (Q.π j)) (κ (Q.π j))))
    let size i := sz₂ (c i) (b i) (d i) (κ i)
    let len i := (κ i - 1) * (c i + b i)
    let finds j (R : Trial _) := ∃ K, R.HasLaw K ∧ FindsGenerators (h j).code K (h j).H (len (Q.π j))
      (1 / 16 + size (Q.π j) * (ε₁ j + 4 * 2 ^ (-(d (Q.π j) : ℝ) / 2)))
    (∀ j, (printed j).circuit.count prepName ≤ size (Q.π j) ∧ (compiled j).circuit.count prepName ≤ size (Q.π j)) ∧
    CTrial Q size (fun _ => 0) compiled ∧ ∀ j, finds j (printed j) ∧ finds j (compiled j) := by
  let g j (a : Fin (c (Q.π j) + b (Q.π j)) → ℕ) :=
    (h j).code.symm (coordBits (κ (Q.π j)) (fun _ => 2) _ fun t => a t)
  have even j (a : Fin _ → ℕ) (ha : ∀ t, 2 ∣ a t) : g j a = elt (L j) (N j) (Ω j) (κ (Q.π j)) (x j) (x' j) a :=
    (Equiv.symm_apply_eq _).2 ((h j).code_elt (a := a) ha).symm
  intro R
  have strings : R = fun j G => stabilizer G (.of (h j).code) (fun a => (h j).code (g j a)) (d (Q.π j)) (κ (Q.π j))
      (U j) (prep j) := by simp only [R, g, Equiv.apply_symm_apply]
  clear_value R g
  subst strings
  have data := (given h hc hb hd hκ coded).congr (g := g) even
  have series j : IsSeries (κ (Q.π j) - 1) (fun _ => c (Q.π j) + b (Q.π j))
      (fun l => gamA (L j) (N j) (Ω j) (κ (Q.π j)) (x j) (x' j) (l + 1) (l + 1))
      fun l => window (g j) 0 (c (Q.π j) + b (Q.π j)) (l + 1) := by
    simp only [window_congr (even j) (Nat.le_add_left 1 _)]
    exact (h j).series.1
  have prepares j {l} (hl : l < κ (Q.π j) - 1) := (h j).prepares (pos (Q.π j)).2 (transforms_printed (N := Spare))
    (transforms_gate (κ := κ (Q.π j)) (pos _).2) (source.near_embedded j) (even j) (j := l + 2)
    (by omega) (by omega)
  have total j {δ δ' : ℝ} (h0 : 0 ≤ δ) (le : δ' ≤ hh (c (Q.π j)) (b (Q.π j)) (d (Q.π j)) (κ (Q.π j)) * δ) :
      muBar (κ (Q.π j) - 1) (fun _ => c (Q.π j) + b (Q.π j)) * ∑ l ∈ Finset.range (κ (Q.π j) - 1),
        (1 + muBelow (fun _ => c (Q.π j) + b (Q.π j)) l : ℝ) * δ' ≤
      sz₂ (c (Q.π j)) (b (Q.π j)) (d (Q.π j)) (κ (Q.π j)) * δ := by
    grw [le]
    simp only [Finset.mul_sum, ← mul_assoc, ← Finset.sum_mul]
    gcongr
    exact_mod_cast (Finset.sum_mul ..).le.trans (sum_le_sz₂ (pos _).1)
  obtain ⟨circuit, -, output⟩ := find_circuit hQ data.computable (.const 0)
    (N := fun i l => singleCount (c i) (b i) (d i) (κ i) (l + 2))
    ((data.weakenPar.preparation (Q := Q.round fun i => κ i - 1) (source.cprep hQ data.coded.len).weakenPar
      (pos ·.1) (core ·.1) (i := fun p => p.2.1.n + 2) (Poly.var.un_n.un_add (.const (UnaryNumber.mk 2)))
      fun _ => Nat.le_add_left ..).cprep ((PBd.const 2).mul data.computable.len.bd).weaken)
    series (fun j _ hl => (prepares j hl).1) fun j _ hl => (prepares j hl).2
  have copies j {G ε} (gate : IsGate G ε) := (copies_stabilizer (d := d (Q.π j)) (pos (Q.π j)).1 gate
    (.of (h j).code) (fun a => (h j).code (g j a)) (source.plain j).1 (source.plain j).2).count_le.trans
      (Nat.cast_le.2 (prepCount₂_le (pos _).2))
  refine ⟨fun j => ⟨copies j isGate_phaseGate, copies j (Sixteenth.Ok.isGate _)⟩,
    circuit.absorb (.const 2) fun i => ?_, fun j => ?_⟩
  · exact sum_succ_le (fun _ => singleCount_le (pos i).2) (fun _ => hh_pos (pos i).2) (sum_le_sz₂ (pos i).1)
  · obtain ⟨K, law, found, K', law', close⟩ := output j
    have replaced := found.replace close
    simp only [add_assoc, ← mul_add, ← Finset.sum_add_distrib] at replaced
    have copies_pos : (0 : ℝ) < hh (c (Q.π j)) (b (Q.π j)) (d (Q.π j)) (κ (Q.π j)) := mod_cast hh_pos (pos _).2
    have delta_nonneg : 0 ≤ delta (d (Q.π j)) := by unfold delta; positivity
    have error_nonneg : 0 ≤ ε₁ j + delta (d (Q.π j)) := add_nonneg (source.near_embedded j).nonneg delta_nonneg
    have room : ∀ h : ℝ, h * ε₁ j + (h - 1) * delta (d (Q.π j)) + 2⁻¹ ^ d (Q.π j) ≤ h * (ε₁ j + delta (d (Q.π j))) :=
      fun h => by linarith [inv_two_pow_le_delta (d (Q.π j))]
    refine ⟨⟨K, law, found.mono (muBelow_const ..).le (add_le_add_right (total j error_nonneg ?_) _)⟩,
      K', law', replaced.mono (muBelow_const ..).le (add_le_add_right (total j error_nonneg ?_) _)⟩
    · linarith
    · rw [mul_div_cancel₀ _ copies_pos.ne']
      exact (add_assoc ..).ge.trans (room _)

end QL.Four
