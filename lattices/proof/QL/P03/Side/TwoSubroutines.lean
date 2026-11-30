/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Built.Universal.Unitary
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Cases
public import QL.P03.Composition.TwoRequests
public import QL.Quantum.Texts.Gates.Kit
import QL.P03.Composition.NearLinear
import QL.P03.Composition.Basic
import QL.Quantum.Built.Universal.Composition.Unit

/-! # Paper 3, proof of Lemma 18.8: the variant of Fact 2.2 for two subroutines -/

public section

namespace QL.P03

open QL.Common

section
variable {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Enc.Injective G] [Spelling G]
  [Spelling.Polys G] [Gates.Bounded G] {E : HEnv} [Spelling.Sound G E] [mode : HMode] [Phase] [Hosts G] [HSlot.Listed]

/-- For a text `t` that makes at most `c` calls in all of two subroutines and whose steps are bounded by a polynomial in
the size of `y`. -/
private theorem composition_two {ι : Type} {δ I : ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (δ i)] [∀ i, Enc (I i)]
    [∀ i, Enc.Injective (I i)] [∀ i x, Enc (O i x)] [∀ i x, Enc.Injective (O i x)] {y : ∀ i, δ i}
    {a₁ o₁ a₂ o₂ b c : ι → ℕ} {P : ∀ i, I i → Prop}
    {t : ∀ p : ((Ctx.given y).ext I P).ι, Alg holeSig (Option (O p.1 p.2.1))}
    (h : HFast ((Ctx.given y).ext I P) (mode := mode.both) (fun p => a₁ p.1 + a₂ p.1) (fun p => o₁ p.1 + o₂ p.1)
      (fun _ => 1) (fun p => c p.1) t) (ha₁ : PolyU (.given y) a₁) (ho₁ : PolyU (.given y) o₁)
    (ha₂ : PolyU (.given y) a₂) (ho₂ : PolyU (.given y) o₂) (hc : PolyU (.given y) c) (hb : PolyU (.given y) b)
    (fit : ∀ i x, P i x → (bitsOf x).length ≤ b i) (allow : mode.allow) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), ∃ S : ∀ i, Σ m, HUnit (b i) m,
      ∀ i (U₁ U₂ : QuantumCircuit G) (wf₁ : U₁.WellFormed) (wf₂ : U₂.WellFormed),
      let D := (S i).2.circuitTwo (U₁.resize (a₁ i) (o₁ i)).trim (U₂.resize (a₂ i) (o₂ i)).trim
      (S i).2.WF (mode := mode.both) (a₁ i + a₂ i) (o₁ i + o₂ i) ∧ ((S i).2.Shares true (2 * c i) ∧ (S i).2.OnFixed) ∧
      (∀ N : ℕ, (leafCount (y i) + 2) ^ C * (U₁.size + U₂.size + 1) * ((U₁.size + U₂.size).log2 + 2) ^ C ≤ N →
        DeterministicTime s.det (y i, U₁, U₂) N (· = D)) ∧ D.WellFormed ∧
      D.size ≤ (leafCount (y i) + 2) ^ C * (1 + (U₁.gates.length + U₂.gates.length)) ∧
      (∀ z hz, (t ⟨i, z, hz⟩).Dist
        (holeLaws (QuantumCircuit.pairBox (wf₁.resize (a₁ i) (o₁ i)) (wf₂.resize (a₂ i) (o₂ i)) E))
        (D.solver z)) ∧
      let V₁ := U₁.resize (a₁ i) (o₁ i); let V₂ := U₂.resize (a₂ i) (o₂ i)
      ∀ A : ∀ z, Universal.Given _ _ → Script (Option (O i z)) → Prop,
        (∀ z hz 𝓡, Universal.Boxed 𝓡 E true → Universal.SpellsAt 𝓡 E (A z 𝓡) (t ⟨i, z, hz⟩)) →
        ∃ 𝓢 : Socket (b i) (S i).1, ((S i).2.expand.job.marked G).Carries V₁ V₂ 𝓢 ∧
          Universal.Implements (fun z : Subtype (P i) => bitsOf z.1) (fun _ => reading) (A ·.1)
            ⟨(V₁.beside V₂ false).socket, some (V₁.beside V₂ true).socket.circuit⟩ 𝓢 := by
  have ha := ha₁.un_add ha₂
  have ho := ho₁.un_add ho₂
  obtain ⟨m, S, -, hS, cost, spec⟩ := h.exists_spelt_two .given ha ho hc hb fit allow
  obtain ⟨k, hk, bound⟩ := Gates.Bounded.exists_bound (G := G)
  obtain ⟨d, hd⟩ := (((PBd.const 96).mul cost).mul ((ha.bd.add ho.bd).add (hk.add (.const 2)))).exists_le
  let x (j : ι × QuantumCircuit G × QuantumCircuit G) := (y j.1, j.2)
  have input : NearLng x (fun j => y j.1) x := .self
  have given : Poly (.given fun j : ι × QuantumCircuit G × QuantumCircuit G => y j.1) fun j => y j.1 := .given
  have short : (Ctx.given fun j : ι × QuantumCircuit G × QuantumCircuit G => y j.1).Le (.given y) (·.1) :=
    given.le_given
  have first := (NearLng.resize input.fst (ha₁.le short) (ho₁.le short) input.snd.fst).trim
  have second := (NearLng.resize input.fst (ha₂.le short) (ho₂.le short) input.snd.snd).trim
  have written : NearLng x (fun j => y j.1) fun j => (S j.1).circuitTwo (j.2.1.resize (a₁ j.1) (o₁ j.1)).trim
      (j.2.2.resize (a₂ j.1) (o₂ j.1)).trim := .load input.fst fun _ le =>
    .hunit_circuitTwo ((hS.le short).le le) ((cost.le short).le le) first.weaken second.weaken NearLng.lg.weaken
  obtain ⟨s, C, time⟩ := exists_dtime_size written (V := (·.2.1)) (V' := (·.2.2)) (fun _ => le_rfl)
    (fun _ => Nat.le_add_right ..) fun _ => Nat.le_add_left ..
  refine ⟨s, C + d, fun i => ⟨m i, S i⟩, fun i U₁ U₂ wf₁ wf₂ => ?_⟩
  obtain ⟨wf, shares, law, tied⟩ := spec i
  replace wf₁ := wf₁.resize (a₁ i) (o₁ i)
  replace wf₂ := wf₂.resize (a₂ i) (o₂ i)
  refine ⟨wf, shares, fun N le => time (i, U₁, U₂) N (le_trans ?_ le), wf.circuitTwo wf₁.trim wf₂.trim, ?_,
    fun z hz => ?_, fun A spells => ?_⟩
  · gcongr <;> omega
  · have size (U : QuantumCircuit G) (a o) : (U.resize a o).trim.size ≤ a + o + (k + 1) * U.gates.length :=
      QuantumCircuit.length_gates_resize (C := U) ▸ QuantumCircuit.size_trim_le_of_arity fun g => (bound g).1
    have sizes : 1 + ((U₁.resize (a₁ i) (o₁ i)).trim.size + (U₂.resize (a₂ i) (o₂ i)).trim.size) ≤
        (a₁ i + a₂ i + (o₁ i + o₂ i) + (k + 2)) * (1 + (U₁.gates.length + U₂.gates.length)) := by
      nlinarith [size U₁ (a₁ i) (o₁ i), size U₂ (a₂ i) (o₂ i),
        Nat.zero_le ((a₁ i + a₂ i + (o₁ i + o₂ i)) * (U₁.gates.length + U₂.gates.length))]
    refine HUnit.size_circuitTwo_le.trans ((Nat.mul_le_mul_left _ sizes).trans ((mul_assoc ..).ge.trans ?_))
    exact Nat.mul_le_mul_right _ ((hd i).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left ..)))
  · obtain ⟨_, trimmed⟩ := QuantumCircuit.emb_pairBox_trim (E := E) wf₁ wf₂
    obtain ⟨_, filled⟩ := HUnit.emb_circuitTwo (E := E) wf wf₁.trim wf₂.trim
    have omitted := (letI := mode.both; trimmed.unit wf)
    have same := (omitted.orc (I := I i) (O := O i)).trans (filled.orc.symm.trans (QuantumCircuit.orc_box _ _ _))
    exact congrFun same z ▸ law _ z hz
  · obtain ⟨𝓑, ready, rfl, given, marked⟩ := QuantumCircuit.exists_plugTwo E wf₁ wf₂
    obtain ⟨𝓢, _, carries, implements⟩ := tied A 𝓑 ready spells
    exact ⟨𝓢, marked carries wf, given ▸ implements⟩

end

/-- P03, proof of Lemma 18.8, step «A variant of Fact 2.2», last sentence, for an arbitrary program: `P` is interpreted
as for Fact 2.2, and its calls are shared out. The unit is that of `HFast.exists_spelt_two`, through which the last
step of the proof goes. -/
theorem exists_togetherTwo (kit : Kit) (𝒢 : GateSet) (h : kit.Fits 𝒢) (P : PolyOracleProgram) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), TogetherTwo 𝒢 P s.det C := by
  obtain ⟨_, equipped⟩ := h.equipped
  let G := 𝒢.Gate
  let _ := HMode.all.gates G
  let _ := Phase.none
  let y (n : Fin 8 → ℕ) (k : Fin 8) := unary (n k)
  have given : Poly (.given y) y := .given
  have arg (k : Fin 8) : PolyU (.given y) (· k) := .of_unary (given.app (.const k))
  have jobs := Request.jobsTwo (G := G) trivial
  have fast := hfast_interpreted (mode := (HMode.all.gates G).both) P (arg 0) (arg 1) ((arg 4).un_add (arg 6))
    ((arg 5).un_add (arg 7)) (arg 2) false (.list_replicate (arg 3) (.const false)) jobs
  simp only [List.length_replicate] at fast
  have input : Poly ((Ctx.given y).ext (fun _ => BinaryTree) fun n z => (bitsOf z).length ≤ 64 * n 0) fun p =>
      padTo (64 * p.1 0) (bitsOf p.2.1) := .pad_bits ((Poly.un_const 64).un_mul (arg 0)).weaken Poly.var.bitsOf
  have shared := (letI := (HMode.all.gates G).both; (fast.le (Ctx.Le.refl.ext.cut input fun _ => trivial)).map
    (f := fun _ r => (reading (.ofFn r) : Option BinaryTree)) (.reading .var Poly.var.ofFn_fun))
  obtain ⟨s, C, S, spec⟩ :=
    composition_two (G := G) (E := Letters.env G) (O := fun _ _ => BinaryTree) shared (arg 4) (arg 5)
    (arg 6) (arg 7) (arg 3) ((Poly.un_const 64).un_mul (arg 0)) (fun _ _ => id) trivial
  refine ⟨s, 9 * C, fun n => (S n).2.expand.job.marked G, fun κ u T Q a₁ o₁ a₂ o₂ U₁ U₂ wf₁ wf₂ hT hQ => ?_⟩
  intro n V₁ V₂ N
  obtain ⟨formed, ⟨shares, fixed⟩, time, wf, size, dist, tied⟩ := spec n U₁ U₂ wf₁ wf₂
  have short : (leafCount (y n) + 2) ^ C ≤ (κ + u + T + 2) ^ (9 * C) := by
    have : leafCount (y n) ≤ _ :=
      leafCount_unary_le (v := n) (b := κ + u + T) fun k => by fin_cases k <;> simp [n] <;> omega
    have : _ ≤ (κ + u + T + 2) ^ 9 := two_pow_mul_le (Nat.le_add_left ..) 8
    exact (Nat.pow_le_pow_left (by omega) C).trans_eq (pow_mul ..).symm
  have expanded := (letI := (HMode.all.gates G).both; formed.expand)
  have calls k : ((S n).2.expand.job.marked G).calls k = 2 * Q := by
    refine (HJob.calls_marked k).trans ((congrFun ((HCirc.kinds_on ..).trans HUnit.kinds_expand) k).trans ?_)
    cases k
    exacts [shares.1, shares.2.trans (one_mul _)]
  have onFixed : Universal.OnFixed (((S n).2.expand.job.marked G).steps.map (·.1)) := by
    simpa only [List.map_flatMap, List.map_map, Function.comp_def, List.map_id'] using fixed.steps
  let t := interpreted G P κ u (a₁ + a₂) (o₁ + o₂) T false (.replicate Q false)
  let script (z : BinaryTree) (𝓡 : Universal.Given (a₁ + a₂) (o₁ + o₂)) : Script (Option BinaryTree) :=
    ⟨_, (t fun k => (bitsOf z).getD k false).bind fun y => .pure (reading (.ofFn y)),
      Sum.rec Trial.coins (Request.trialTwo 𝓡)⟩
  have spelt z 𝓡 (boxed : Universal.Boxed 𝓡 (Letters.env G) true) :
      Universal.SpellsAt 𝓡 (Letters.env G) (· = script z 𝓡) (((t fun k => (bitsOf z).getD k false).subst
        (runner (Request.jobTwo (a₁ + a₂) (o₁ + o₂)) (o₁ + o₂)).run).bind fun y => .pure (reading (.ofFn y))) :=
    spellsAt_two trivial (fun _ _ tries =>
      letI := (HMode.all.gates G).both
      (serves_interpreted (fun R wf => ⟨jobs.wf wf, tries R wf⟩) _).bind fun _ _ => .pure _) boxed
  obtain ⟨𝓢, carries, implements⟩ := tied (fun z 𝓡 => (· = script z 𝓡)) fun z _ => spelt z
  refine ⟨(letI := (HMode.all.gates G).both; expanded.job.marked), calls, (time N ?_).mono le_rfl le_rfl ?_⟩
  · unfold N
    gcongr
    omega
  rintro _ rfl
  refine ⟨wf, HUnit.unitary_circuitTwo, rfl, size.trans (Nat.mul_le_mul_right _ short),
    copied_marked equipped.own (C := V₁.trim) (D := V₂.trim) expanded, ⟨t, 𝓢, onFixed, carries, implements,
      fun α _ x hx ⟨γ, _, μ, h⟩ => generates_interpreted hx h.formed h.size (asks_replicate (fun _ => le_rfl) h.calls)⟩,
    fun α γ _ _ x hx μ h z => ?_⟩
  · obtain ⟨ν, _, text, rfl, spelt⟩ := law_interpreted hx h.formed h.size (asks_replicate (fun _ => le_rfl) h.calls)
      (QuantumCircuit.law_jobTwo_mem (wf₁.resize ..) (wf₂.resize ..) (Letters.env G) trivial) h.output
    have same := (ite_eq_left hx).symm.trans ((dist _ hx).unique (text.map _))
    exact (map_reading_apply _ (enc z)).symm.trans
      ((congrFun (congrArg _ same) _).trans ((map_reading_apply _ (enc z)).trans (spelt z)))

end QL.P03
