/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P02.Q.Chain
import QL.P02.Background.Program
public import QLStatement.P02.Lemmas.Three.Decoder
import QL.Quantum.Texts.Close.Mixture
import QL.Quantum.Built.Universal.Composition.Unit
public import QL.Quantum.Texts.Gates.Kit
import QL.Quantum.Listing.Units.Templates
import QL.Close.Short.FP
import QL.Close.Party.Bridge
import QL.Comb.Fun
import Batteries.Data.BitVec.Lemmas
import QL.Close.Short.ToPoly
public import QL.Host.Stacks.Plain

/-! # Paper 2, Lemma 19.4 on the machine: the description of a program is an input

The hypothesis `kit.Fits 𝒢` says that the kit describes the set of gates `𝒢`. -/

public section

namespace QL.P02

open Alg Crypto Crypto.Quantum Ket Common Matrix

variable {G : Type} [Gates G]

/-- The template of a chain. -/
theorem chained [Gates.Matrices G] [Enc G] [Letters G] {a' o' j : ℕ} {T : HUnit a' o'} (h : T.Chain j) :
    Chained (T.template G) j := by
  refine chained_of_spelt h fun cs t p hp => ?_
  obtain ⟨q, hq, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨g, letter, hp⟩ := List.mem_flatMap.1 hp
  have same {γ l} (hq : q ∈ Placed.on γ l) : Equals p.gate γ :=
    gate_of_mem_on hq ▸ gate_of_mem_on hp ▸ (Letters.is_letter (Option.mem_toList.1 letter)).imp fun _ h => h.2
  simp only [Gate.placed_machine, Gate.native, List.mem_append, or_assoc] at hq
  exact hq.imp same (.imp same same)

section
variable [Spelling G] {a' o' c : ℕ} {T : HUnit (a' + c) o'} {V : Common.QuantumCircuit G}

/-- The places of the coins. -/
private def coinAt (T : HUnit (a' + c) o') (V : Common.QuantumCircuit G) (i : Fin c) :=
  T.inward.spot V (.inl (i.castAdd _))

/-- The places of the copies. -/
private def regAt (T : HUnit (a' + c) o') (V : Common.QuantumCircuit G) (r : Fin T.r) (p : Fin V.otherQubits) :=
  T.inward.spot V (.inr (r, p))

private theorem injective_places : (Sum.elim (coinAt T V) (regAt T V).uncurry).Injective := by
  have : Sum.elim (coinAt T V) (regAt T V).uncurry = T.inward.spot V ∘ Sum.map (Fin.castAdd _) id :=
    funext (by rintro (_ | _) <;> rfl)
  exact this ▸ HUnit.spot_injective.comp ((Fin.castAdd_injective ..).sumMap Function.injective_id)

/-- The vector of the unit, at the places of its wires and registers, is `𝔞`. -/
private theorem start_eq (φ : BitVec V.otherQubits → ℂ) (hE : (T.inward.laid V).Injective) :
    adviceVec φ (coinAt T V) (regAt T V) = funMatrix (T.inward.laid V) *ᵥ T.plus φ := by
  have inj := HUnit.spot_injective (T := T.inward) (C := V)
  funext h
  let p₀ : (Fin (c + T.w) → Bool) × (Fin T.r → BitVec V.otherQubits) :=
    (fun k => h[T.inward.spot V (.inl k)], fun r => .ofFnLE fun q => h[regAt T V r q])
  have blank : (∀ q, (∀ i, coinAt T V i ≠ q) → (∀ r p, regAt T V r p ≠ q) → h[q] = false) ↔
      (fun k : Fin T.w => p₀.1 (k.natAdd c)) = (fun _ => false) ∧ ∀ q, (∀ k, T.inward.spot V k ≠ q) → h[q] = false := by
    refine ⟨fun H => ⟨funext fun k => H _ (fun i e => ?_) fun _ _ e => Sum.inr_ne_inl (inj e),
      fun q hq => H q (fun _ => hq _) fun _ _ => hq _⟩, fun H q h₁ h₂ => ?_⟩
    · have := congrArg Fin.val (Sum.inl_injective (inj e))
      simp at this
      omega
    · refine by_contra fun ne => ne (H.2 q ?_)
      rintro (k | k) rfl
      · induction k using Fin.addCases with
        | left i => exact h₁ i rfl
        | right i => exact ne (congrFun H.1 i)
      · exact h₂ k.1 k.2 rfl
  by_cases off : ∀ q, (∀ k, T.inward.spot V k ≠ q) → h[q] = false
  · have back : h = T.inward.laid V p₀ := by
      refine BitVec.eq_of_getElem_eq fun i hi => .trans ?_ (BitVec.getElem_ofFnLE ..).symm
      refine (congrFun (inj.extend_eq (z := fun q => h[q]) ?_ fun q hq => off q hq) ⟨i, hi⟩).symm
      rintro (k | k)
      exacts [rfl, (BitVec.getElem_ofFnLE (fun q => h[regAt T V k.1 q]) k.2 k.2.2).symm]
    refine .trans ?_ ((congrArg _ back).trans (funMatrix_mulVec_apply hE _ p₀)).symm
    simp only [adviceVec, blank, and_iff_left off, HUnit.plus, tensorOfTwo_apply, tensorOfFamily_apply, Pi.single_apply]
    split <;> simp [p₀]
  · rw [adviceVec, ite_eq_right fun H => off (blank.1 H).2, funMatrix_mulVec_of_ne fun p e => off fun q hq => ?_]
    rw [e]
    exact (BitVec.getElem_ofFnLE ..).trans (Function.extend_apply' _ _ _ fun ⟨k, e⟩ => hq k e)

variable [Gates.Matrices G] [Gates.Lawful G] {E : HEnv} [Spelling.Sound G E] [HMode] [Phase] [Hosts G]
  (h : T.WF V.inputQubits V.outputQubits) (hV : V.WellFormed) (φ : V.Advice)

/-- The circuit, started on `𝔞`, has the law of the unit with its coins in superposition. -/
private theorem exists_start : ∃ 𝔞 : (T.inward.circuit V).Advice, 𝔞.1 = adviceVec φ.1 (coinAt T V) (regAt T V) ∧
    ∀ x, (T.inward.circuit V).lawFrom 𝔞 x = (T.plusBox h (V.box hV φ E)).law x :=
  have emb := HUnit.emb_spot h.inward hV
  have unit := HUnit.nsq_plus (T := T) (V.box hV φ E)
  ⟨⟨_, emb.nsq_map unit⟩, (start_eq _ emb.inj).symm, fun x =>
    (Common.QuantumCircuit.lawFrom_box (h.inward.circuit hV) _ x E).symm.trans ((emb.start unit).law x)⟩

include h hV E in
/-- The template carries out the printed circuit, the coins lying in its work register. -/
private theorem carriesWith {j ρ} {work : _ → _ → Fin ρ → Bool}
    (carries : T.CarriesChain V.inputQubits V.outputQubits j work) :
    let 𝓤 := chain V.socket j o' work
    CarriesWith (T.inward.template G) V 𝓤 (Fin.append (·.1) (a' + o' + coinAt T V ·)) a' (𝓤.zero.1, 𝓤.zero.2.1, ·) := by
  obtain ⟨e, carries, start⟩ := carries (.single (V.box hV V.blank E)) Plug.good_single
  have keeps : Lined.Keeps (Hole.inWire a' c o' T.w) := .of <| by
    rintro _ _ _ ⟨k, l, rfl, rfl, step⟩
    exact ⟨_, _, rfl, rfl, (congrArg (c + ·) step).trans (Nat.add_assoc ..).symm⟩
  obtain ⟨place, bit, blank, regs, compiled⟩ := Plug.Carries.exists_placed (G' := G) (U := T.inward)
    (Compiles.forget carries.2 False.elim) h.wf h.inward HUnit.inWire_injective keeps (HCirc.unroll_on ..)
  have ins i : (Hole.wires _ _ _ (Hole.inWire a' c o' T.w (.inl i)) : ℕ) =
      Fin.append (·.1) (a' + o' + coinAt T V ·) i := by
    induction i using Fin.addCases <;> simp [Hole.inWire] <;> rfl
  have text : HEq _ (chain V.socket j o' work).circuit :=
    congr_arg_heq (fun 𝓢 : Socket V.inputQubits V.outputQubits => (chain 𝓢 j o' work).circuit)
      (Plug.socket_single hV V.blank E)
  refine ⟨fun x p => place (T.at' x (p.1, e p.2)), fun x p => ⟨fun i => ins i ▸ bit _ (.inl i),
    fun i => bit _ (.inr (.inl i))⟩, fun x g => ⟨?_, fun q off => ?_⟩, eq_of_heq text ▸ compiled⟩
  · refine .trans ?_ (start g).2
    rw [funext (regs _)]
    exact (List.ofFn_congr HUnit.r_template.symm _).symm
  · by_cases known : ∃ i, (Hole.wires _ _ _ (Hole.inWire a' c o' T.w i) : ℕ) = q
    · obtain ⟨i | i | i, rfl⟩ := known
      · exact absurd (ins i).symm (off i)
      · exact bit ..
      · exact (bit ..).trans (congrFun (start g).1 i)
    · exact blank _ _ fun i same => known ⟨i, same⟩

end

/-- What the decoder reads off the output of the program. -/
private noncomputable def point (k : ℕ) {m : ℕ} (r : Option (BitVec m)) : Coefficients k := (r.bind said).getD 0

private theorem point_lt {k m : ℕ} (r : Option (BitVec m)) (b) : 2 * |point k r b| < 2 ^ (m + 1) := by
  unfold point
  rcases e : (r.bind said : Option (Coefficients k)) with _ | v
  · simp
  obtain ⟨r, -, e⟩ := Option.bind_eq_some_iff.1 e
  have short : (bitsOf v).length + 1 ≤ m := by simpa using (said_eq_some.1 e).length_le
  have := (abs_lt_two_pow_leafCount (v b)).trans_le (pow_le_pow_right₀ one_le_two
    ((leafCount_apply_le v b).trans ((leafCount_le_length_bitsOf v).trans (Nat.le_of_succ_le short))))
  rw [pow_succ, Option.getD_some]
  linarith

open ProgramTable in
/-- The interpreter, run on a uniform tape, makes the runs and has the law of the program. -/
private theorem Consults.exists_tape [Gates.Matrices G] [Gates.Lawful G] {k l t j d n} {V : Common.QuantumCircuit G}
    {φ : V.Advice} {P} {x : Coset k l} {μ} (hV : V.WellFormed) (hd : DescribesAt d nameNo P n)
    (h : Consults P (V.lawFrom φ) t j x μ) (E : HEnv) :
    let u := described V.inputQubits V.outputQubits d n [(wordsOf x).length] (wordsOf x) t (64 * t)
    ∃ ν : (Fin (64 * t) → Bool) → PMF (Coefficients k), (PMF.uniformOfFintype _).bind ν = μ ∧ ∀ r,
      (taped (point k) u (.ofFn r)).total (runsAns V.outputQubits) 1 ≤ j ∧
        (taped (point k) u (.ofFn r)).Dist (runsLaws (V.box hV φ E)) (ν r) := by
  classical
  intro u
  rw [show u = P.output _ _ 0 t _ _ from hd.described h.steps]
  obtain ⟨ν, dist, law⟩ := exists_dist_onTape (f := point k) (V.box hV φ E)
    (P.within_output _ [(wordsOf x).length] 0 t (wordsOf x) (64 * t))
  have runs :=
    Prog.onRuns_iff (P := P) (ar := runAr V.inputQubits V.outputQubits) (Φ := (·.calls (.inl (some none)) ≤ j))
    (ps := [(wordsOf x).length]) (w := 0) (T := t) (Inp := (· = wordsOf x)) (fun _ _ => id) |>.1 (by
      rintro O R _ rfl r hr
      replace hr : r ∈ runsWith P [(wordsOf x).length] t (wordsOf x) O 0 := by
        rw [runsWith, Prog.run_eq_runOn]
        convert hr
      exact ⟨(h.steps.2 O r hr).1, h.runs O r hr⟩) _ rfl
  refine ⟨ν, law.trans (PMF.eq_of_le fun y => ?_), fun r => ⟨total_onTape (Comp.within_of_all
    (ITree.all_map.2 (runs.mono fun es _ le => le_trans (le_of_eq ?_) le.2))), dist r⟩⟩
  · have same : boxRuns (V.box hV φ E) = freshRuns (V.lawFrom φ) :=
      congrArg _ (funext₂ fun _ => fun
        | none => funext fun q => congrArg (PMF.map BitVec.ofFnLE) (V.lawFrom_box hV φ _ E))
    have said := (map_said
      (((Tape.lawOf (freshRuns (V.lawFrom φ)) (P.output _ _ 0 t (wordsOf x) (64 * t)) []).map (·.1))) y).trans
      ((PMF.tsum_map_mul ..).trans (((Tape.worth_eq_lawOf (Prog.Classical.output h.steps.1 ..) _ _ _).symm.trans
        (Tape.mean_output h.steps.1 (fun _ _ p => (runs.path p).1) fun r _ => if Says r y then 1 else 0).symm).trans
          (h.law y)))
    rw [same, ← said, show point k = (·.getD 0) ∘ (·.bind Common.said) from rfl, ← PMF.map_comp]
    exact le_trans (le_of_eq (ite_eq_left rfl).symm) ((ENNReal.le_tsum (some y)).trans_eq (PMF.map_apply ..).symm)
  · exact .trans (by simp) (Comp.Trace.weight_indicator (fun x => decide (x = .inl (some none))) es)

private theorem cast_regs {n c j j' w : ℕ} (coin : Fin c → Fin n) (reg : Fin j → Fin w → Fin n) (e : j' = j) :
    ((Sum.elim coin reg.uncurry).Injective → (Sum.elim coin (reg ∘ Fin.cast e).uncurry).Injective) ∧
      ∀ φ, adviceVec φ coin reg = adviceVec φ coin (reg ∘ Fin.cast e) := by
  subst e
  exact ⟨id, fun _ => rfl⟩

/-- The circuit of the unit is a decoder. -/
private theorem decodes [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Letters G] [HMode] [Phase] [Hosts G]
    (foreign : ∀ g : G, Letters.own g = none) {k l t j d} {V : Common.QuantumCircuit G}
    {T : HUnit (k * l + 64 * t) (k * (64 * t + 1))} (wf : T.WF V.inputQubits V.outputQubits) (hV : V.WellFormed) {ρ}
    {work : _ → _ → Fin ρ → Bool} (carries : T.CarriesChain V.inputQubits V.outputQubits j work)
    (asks : ∀ φ P, ProgramTable.DescribesAt d.1 nameNo P d.2 → ∀ (x : Coset k l) μ,
      Consults P (V.lawFrom φ) t j x μ → ∀ r,
      let value n u := Chain.first n (work (Fin.append (vecBits _ x) r) u)
      AsksAs P V.outputQubits t j x (.ofFn r) (value V.inputQubits) fun u => coefOf k (64 * t + 1) (value _ u))
    (law : ∀ φ P, ProgramTable.DescribesAt d.1 nameNo P d.2 → ∀ x μ, Consults P (V.lawFrom φ) t j x μ →
      (boxDecoder (T.plusBox wf (V.box hV φ (Letters.env G)))).law x = μ) :
    DecoderOf V V.lawFrom Eq k l t j d (T.inward.template G) (T.inward.circuit V) := by
  obtain ⟨Z, copied⟩ := P03.exists_copiedAt (G := G) T.inward.expand
  refine ⟨rfl, rfl, coinAt T V, regAt T V ∘ Fin.cast HUnit.r_template, wf.inward.circuit hV, HUnit.unitary_circuit,
    wf.inward.template, (cast_regs _ _ _).1 injective_places,
    ⟨_, _, _, fun r p => ?_, copied V (fun _ _ => .of_foreign (foreign _)) wf.inward.expand⟩,
    ⟨ρ, work, carriesWith (E := Letters.env G) wf hV carries, asks⟩, fun φ => ?_⟩
  · rw [Nat.add_sub_cancel_left]
    rfl
  · obtain ⟨𝔞, e, same⟩ := exists_start wf hV φ
    exact ⟨φ, rfl, 𝔞, e.trans ((cast_regs _ _ _).2 _), fun P hd x μ h =>
      (congrArg _ (same _)).trans ((law_boxDecoder ..).symm.trans (law φ P hd x μ h))⟩

private theorem sz_le {k l t j a o : ℕ} {d : ProgramTable.Table × ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    leafCount (fun i => unary (![k, l, t, j, a, o] i), d) + 2 ≤ (t + j + k * l + bitSize d + a + o + 2) ^ 8 := by
  have : k ≤ k * l := Nat.le_mul_of_pos_right _ hl
  have : l ≤ k * l := Nat.le_mul_of_pos_left _ hk
  have numbers : leafCount (fun i => unary (![k, l, t, j, a, o] i)) ≤
      3 * (6 * 6) + 1 + 6 * ((t + j + k * l + a + o) * 2 + 1) := by
    refine leafCount_vector_le fun i => (leafCount_le_mul (k := 2) fun _ _ => one_le_two).trans ?_
    fin_cases i <;> simp [unary] <;> omega
  have : leafCount d ≤ bitSize d := leafCount_le_length_bitsOf d
  have : 2 ^ 7 * (t + j + k * l + bitSize d + a + o + 2) ≤ (t + j + k * l + bitSize d + a + o + 2) ^ 8 := by
    rw [pow_succ _ 7]
    gcongr
    omega
  change leafCount (fun i => unary (![k, l, t, j, a, o] i)) + leafCount d + 2 ≤ _
  omega

/-- The decoder for a program that is given by its description: the algorithm is the interpreter. The copies are those
of `pad V`, which has the input and output qubits of the given circuit `V`. -/
private theorem exists_decoderBy (kit : Kit) (𝒢 : GateSet) (fits : kit.Fits 𝒢)
    {pad : Common.QuantumCircuit 𝒢.Gate → Common.QuantumCircuit 𝒢.Gate}
    (fast : ∀ {Γ V}, Poly Γ V → Poly Γ fun i => pad (V i))
    (keeps : ∀ V, V.WellFormed → (pad V).WellFormed ∧ (pad V).inputQubits = V.inputQubits ∧
      (pad V).outputQubits = V.outputQubits) :
    ∃ᵈ (s : Machine.Source) (s' : Machine.Source) (C : ℕ) (e : ℕ),
      DecoderBy 𝒢 s.plain s'.plain C e fun V => DecoderOf (pad V) (pad V).lawFrom Eq := by
  obtain ⟨letters, equipped⟩ := fits.equipped
  let callsAndGates := HMode.plain.gates 𝒢.Gate
  let withoutT := Phase.none
  let Γ := Ctx.given fun i : (Fin 6 → ℕ) × ProgramTable.Table × ℕ => (fun k => unary (i.1 k), i.2)
  have G : Poly Γ fun i => (fun k => unary (i.1 k), i.2) := .given
  have g (k : Fin 6) : PolyU Γ fun i => i.1 k := .of_unary (G.fst.app (.const k))
  have hc := (Poly.un_const 64).un_mul (g 2)
  let Θ := Γ.all fun i => Coset (i.1 0) (i.1 1) × (Fin (64 * i.1 2) → Bool)
  have x : Poly Θ fun p => wordsOf p.2.1.1 := Poly.var.fst.wordsOf
  obtain ⟨T, hT, cost, impl⟩ :=
    exists_chain_decoder (.of G.un_leafCount .sz) (g 0) (g 1) hc.un_succ (g 4) (g 5) (g 3) hc
    (brisk_onTape (Γ := Θ) (f := fun p => point (p.1.1 0)) G.snd.fst.weaken G.snd.snd.weaken
      (x.list_length.cons .nil) ((PBd.length x).of_le fun _ => by simp) x (g 4).weaken (g 5).weaken hc.weaken
      (g 2).weaken Poly.var.snd.ofFn_fun ((Poly.var.option_bind (ProgramTable.poly_said
        (.pi (.fin (g 0).weaken⁺) .int) hc.weaken⁺ .var)).option_getD
          (.fun_const (.fin (g 0).weaken⁺) (.const (0 : ℤ)))))
  have hU := hT.hunit_inward ((g 0).un_mul (g 1)) hc
  have cost' : PBd Γ fun i => (T i).inward.cost := cost.of_le fun _ => HUnit.cost_inward.le
  obtain ⟨s', C', fp'⟩ := Poly.exists_fp (β := fun _ => Template 𝒢.Gate) hU.hunit_template
  obtain ⟨e, he⟩ := ((PBd.const 6).mul cost').exists_le
  let Δ := Ctx.given fun i : (Fin 4 → ℕ) × (ProgramTable.Table × ℕ) × Common.QuantumCircuit 𝒢.Gate =>
    (fun k => unary (i.1 k), i.2)
  have H : Poly Δ fun i => (fun k => unary (i.1 k), i.2) := .given
  let φ (z : Δ.ι) : Γ.ι := (![z.1 0, z.1 1, z.1 2, z.1 3, z.2.2.inputQubits, z.2.2.outputQubits], z.2.1)
  have h (k : Fin 4) : Poly Δ fun i => unary (i.1 k) := H.fst.app (.const k)
  have hφ : Poly Δ fun z => (fun k => unary ((φ z).1 k), (φ z).2) :=
    (Poly.of_ofFn' (.un_const 6) (((h 0).cons ((h 1).cons ((h 2).cons ((h 3).cons ((Poly.unary H.snd.snd.circuit_a).cons
      ((Poly.unary H.snd.snd.circuit_o).cons .nil)))))).congr fun _ => rfl)).mk H.snd.fst
  have le : Δ.Le Γ φ := hφ.le_given
  obtain ⟨s, C, fp⟩ := Poly.exists_fp (β := fun _ => Common.QuantumCircuit 𝒢.Gate)
    ((hU.le le).hunit_circuit (cost'.le le) (fast H.snd.snd))
  refine ⟨s, s', C + C', 8 * e, _, _, fp _ (Nat.le_add_right ..), fp' _ (Nat.le_add_left ..), fun k l t j d V₀ h₀ => ?_⟩
  obtain ⟨hV, ins, outs⟩ := keeps V₀ h₀
  dsimp only [φ]
  rw [← ins, ← outs]
  generalize pad V₀ = V at hV ⊢
  obtain ⟨wf, chain, ⟨ρ, work, carries, replays⟩, law⟩ := impl (![k, l, t, j, V.inputQubits, V.outputQubits], d)
  refine ⟨chained chain.inward, fun hk hl => (HUnit.size_template_le.trans (he _)).trans
    ((Nat.pow_le_pow_left (sz_le hk hl) e).trans_eq (pow_mul ..).symm),
    decodes Gates.Equipped.own wf hV carries (fun φ P hd x μ h r => ?_) fun φ P hd x μ h => ?_⟩
  all_goals obtain ⟨ν, rfl, hν⟩ := h.exists_tape hV hd (Letters.env 𝒢.Gate)
  · exact asksAs_of_replays (f := point k) h.steps (fun _ _ spelt => congrArg (·.getD 0) (said_eq_some.2 spelt))
      (hd.described h.steps ▸ replays (x, r) (hν r).1 (sure_onTape point_lt))
  · exact law wf _ x ν fun r => ⟨(hν r).1, sure_onTape point_lt, (hν r).2⟩

/-- P02 Lemma 19.4; P03 Lemma 2.4, for a program that is given by its description. -/
theorem exists_algDecoder (kit : Kit) (𝒢 : GateSet) (fits : kit.Fits 𝒢) :
    ∃ᵈ (s : Machine.Source) (s' : Machine.Source) (C : ℕ) (e : ℕ), AlgDecoder 𝒢 s.plain s'.plain C e :=
  exists_decoderBy kit 𝒢 fits (pad := id) id fun _ h => ⟨h, rfl, rfl⟩

/-- `Consults` can be met (a witness): in rank one, for `R = 2`, a program writes the word `23`, which spells the point
`0`; it makes none of the `j` runs that it may make. -/
theorem exists_consults (V : Common.QuantumCircuit) (φ : V.Advice) (j : ℕ) :
    ∃ P, Consults (k := 1) (l := 1) P (V.lawFrom φ) 9 j 0 (.pure 0) := by
  classical
  let P : Prog (Adjoin (Adjoin Empty)) Empty := .cons (.atom (.const 0 23)) (.cons (.atom (.st 0 0)) .nil)
  let x : Coset 1 1 := 0
  obtain ⟨l, tree, cost, spelt⟩ :
      ∃ l, P.tree (runAr V.inputQubits V.outputQubits).qsig 0 0 (.start [(wordsOf x).length] (wordsOf x)) 9 =
      .done l ∧ 3 + l.2.steps ≤ 9 ∧ l.1.aregs 0 = 0 ∧ l.1.mem 0 = 23 := ⟨_, rfl, by decide, rfl, rfl⟩
  replace spelt : Says (l.1.result (64 * 9)) (0 : Coefficients 1) := by
    have bits : true :: Enc.bitsOf (0 : Coefficients 1) = [true, true, true, false, true, false, false, false] := by
      decide
    refine List.prefix_iff_getElem.2 ⟨by rw [List.length_ofFn]; decide, fun i hi => ?_⟩
    have short : i < 8 := hi
    rw [List.getElem_ofFn, getLsbD_readBits _ _ _ _ (Fin.is_lt _), spelt.1, Nat.div_eq_of_lt (short.trans (by decide)),
      spelt.2]
    simp only [bits]
    interval_cases i <;> simp [wordBits]
  have words : Prog.wt (wordsOf x).length = 1 := Prog.wt_eq_one (by decide)
  have halts : HaltsWith (runAr V.inputQubits V.outputQubits) P [(wordsOf x).length] 9 (wordsOf x) :=
    Tape.haltsWith_iff.2
    ⟨rfl, tree.symm.subst (motive := (ITree.All · _)) <|
      .done (show 2 + (Prog.wt (wordsOf x).length + 0) + l.2.steps + 0 ≤ 9 by omega)⟩
  refine ⟨P, halts, fun O r hr => ?_, fun y => ?_⟩
  · rw [runsWith, Prog.run_eq_runOn] at hr
    exact ((Prog.onRuns_iff (Φ := (·.calls (.inl (some none)) ≤ j)) (Inp := (· = wordsOf x)) fun _ _ => id).2
      (by rintro _ rfl; exact (Tape.haltsWith_iff.1 halts).2.and (tree ▸ .done zero_le)) O _ _ rfl r hr).2
  · refine (Tape.mean_output halts.1 halts.timely fun r _ => if Says r y then 1 else 0).trans ?_
    rw [Prog.output, tree]
    obtain rfl | other := eq_or_ne y 0
    · exact (ite_eq_left spelt).trans (PMF.pure_apply_self _).symm
    · exact (ite_eq_right fun said => other (said.unique spelt)).trans (PMF.pure_apply_of_ne _ _ other).symm

/-! ## Mixed advice -/

section
variable {V : Common.QuantumCircuit G} {n : ℕ}

private theorem wf_widen (h : V.WellFormed) : (withIdle V n).WellFormed :=
  h.relabel (Fin.castLE_injective _) fun _ => id

private theorem gates_widen [Spelling G] :
    (withIdle V n).unit.gates = V.unit.gates.on (Sum.map id (Sum.map id (Fin.castAdd n))) id := by
  let e := Fin.castLE (Nat.add_le_add_left (V.otherQubits.le_add_right n) (V.inputQubits + V.outputQubits))
  have wires (q) : (Hole.wires V.inputQubits V.outputQubits (V.otherQubits + n)).symm (e q) =
      Sum.map id (Sum.map id (Fin.castAdd n)) ((Hole.wires ..).symm q) := by
    obtain ⟨s, rfl⟩ := (Hole.wires V.inputQubits V.outputQubits V.otherQubits).surjective q
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq]
    rcases s with i | i | i <;> rfl
  have gates : (withIdle V n).gates.flatMap Placed.hgates =
      (V.gates.flatMap (Placed.hgates (ρ := Fin 0))).map (HGate.map e id) := by
    have : (withIdle V n).gates =
        V.gates.map fun g => ⟨g.gate, e ∘ g.qubit, (Fin.castLE_injective _).comp g.distinct⟩ := by
      simp only [Common.QuantumCircuit.gates, List.filterMap_map, List.map_filterMap]
      exact List.filterMap_congr fun s _ => by cases s <;> rfl
    rw [this, List.flatMap_map, List.map_flatMap]
    exact List.flatMap_congr fun g _ => (g.map_hgates (Fin.castLE_injective _)).symm
  dsimp only [Common.QuantumCircuit.unit]
  rw [HCirc.on_on, gates]
  simp [wires, HCirc.on, HCirc.of, HGate.map_map]

/-- The contents of the old and of the added qubits. -/
private def both (p : BitVec V.otherQubits × BitVec n) : BitVec (V.otherQubits + n) :=
  .ofFnLE (Fin.append (p.1[·]) (p.2[·]))

private theorem bits_both (p : BitVec V.otherQubits × BitVec n) :
    (fun i : Fin (V.otherQubits + n) => (both p)[i]) = Fin.append (p.1[·]) (p.2[·]) :=
  funext fun _ => BitVec.getElem_ofFnLE ..

private theorem both_injective : (both (V := V) (n := n)).Injective := fun p q e => by
  have := (bits_both p).symm.trans (e ▸ bits_both q)
  refine Prod.ext (BitVec.eq_of_getElem_eq fun i hi => ?_) (BitVec.eq_of_getElem_eq fun i hi => ?_)
  · exact (Fin.append_left ..).symm.trans ((congrFun this (.castAdd _ ⟨i, hi⟩)).trans (Fin.append_left ..))
  · exact (Fin.append_right ..).symm.trans ((congrFun this (.natAdd _ ⟨i, hi⟩)).trans (Fin.append_right ..))

/-- No gate acts on the added qubits. -/
private theorem mulVec_widen [Gates.Matrices G] [Gates.Lawful G] [Spelling G] {E : HEnv} [Spelling.Sound G E] [HMode]
    [Phase] [Hosts G] (h : V.WellFormed) (x) (χ : (Fin V.outputQubits → Bool) × BitVec (V.otherQubits + n) → ℂ)
    (u : BitVec n) :
    (fun p => (((withIdle V n).box (wf_widen h) (Common.QuantumCircuit.blank _)).V x *ᵥ χ) (p.1, both (p.2, u))) =
      (V.box h V.blank).V x *ᵥ fun p => χ (p.1, both (p.2, u)) := by
  let ι : Fin V.inputQubits ⊕ Fin V.outputQubits ⊕ Fin V.otherQubits →
      Fin V.inputQubits ⊕ Fin V.outputQubits ⊕ Fin (V.otherQubits + n) := Sum.map id (Sum.map id (Fin.castAdd n))
  have inj : ι.Injective := Function.injective_id.sumMap (Function.injective_id.sumMap (Fin.castAdd_injective ..))
  let Ψ : HAmp (Fin V.inputQubits ⊕ Fin V.outputQubits ⊕ Fin (V.otherQubits + n)) (Fin 0) Unit :=
    fun p => χ (fun k => p.1 (.inr (.inl k)), .ofFnLE fun k => p.1 (.inr (.inr k)))
  let rest : Fin V.inputQubits ⊕ Fin V.outputQubits ⊕ Fin (V.otherQubits + n) → Bool :=
    Sum.elim x (Sum.elim ⊥ (Fin.append ⊥ (u[·])))
  have pull := HCirc.pulls_on (C := V.unit.gates) (β := .empty E) inj Function.injective_id rest (fun _ => ()) Ψ
  have unit {C : Common.QuantumCircuit G} (h : C.WellFormed) (x φ) :=
    (((Common.QuantumCircuit.emb_unit h).V x).inv ((C.unit.box (h.unit 0 0) (.empty E)).unitary x)
      ((C.box h C.blank E).unitary x)).pull φ
  have moved (p : (Fin V.outputQubits → Bool) × BitVec V.otherQubits) :
      Function.extend ι (Sum.elim x (Sum.elim p.1 (p.2[·]))) rest =
      Sum.elim x (Sum.elim p.1 fun i => (both (p.2, u))[i]) := by
    rw [bits_both]
    refine inj.extend_eq (by rintro (i | i | i) <;> simp [ι]) ?_
    rintro (i | i | i) hi
    · rfl
    · exact (hi (.inr (.inl i)) rfl).elim
    · induction i using Fin.addCases with
      | left i => exact (hi (.inr (.inr i)) rfl).elim
      | right i => simp [rest]
  have old : (Ψ ∘ (withIdle V n).unit.at' x) ∘ Prod.map id (fun v : BitVec _ => ((v[·]), nofun)) = χ :=
    funext fun p => congrArg (fun v => χ (p.1, v)) (BitVec.eq_of_getElem_eq fun _ _ => BitVec.getElem_ofFnLE ..)
  let place (p : (_ → Bool) × (Fin 0 → Unit)) := (Function.extend ι p.1 rest, Function.extend id p.2 fun _ => ())
  have new : ((Ψ ∘ place) ∘ V.unit.at' x) ∘ Prod.map id (fun v : BitVec _ => ((v[·]), nofun)) =
      fun p => χ (p.1, both (p.2, u)) := funext fun q =>
    (congrArg (fun y => Ψ (y, default)) (moved q)).trans (congrArg (fun v => χ (q.1, v))
      (BitVec.eq_of_getElem_eq fun i hi => BitVec.getElem_ofFnLE (fun k => (both (q.2, u))[k]) i hi))
  have wide := (congrArg (· ∘ _) (((wf_widen h).unit 0 0).act_at (.empty E) x Ψ)).trans
    ((unit (wf_widen h) x _).trans (congrArg _ old))
  have narrow := (congrArg (· ∘ _) ((h.unit 0 0).act_at (.empty E) x (Ψ ∘ place))).trans
    ((unit h x _).trans (congrArg _ new))
  rw [gates_widen] at wide
  funext p
  refine (congrFun wide _).symm.trans (.trans ?_ ((congrFun pull _).trans (congrFun narrow p)))
  exact congrArg (fun y => (V.unit.gates.on ι id).act (.empty E) Ψ (y, fun _ => ())) (moved p).symm

end

/-- The purification in Lemma 19.4. -/
theorem purifies {𝒢 : GateSet} {kit : Kit} (fits : kit.Fits 𝒢) : Purifies 𝒢 := fun V σ h => by
  obtain ⟨letters, equipped⟩ := fits.equipped
  let callsAndGates := HMode.plain.gates 𝒢.Gate
  let withoutT := Phase.none
  have unit : nsq (funMatrix both *ᵥ (V.boxM h σ).adv) = 1 :=
    (nsq_mulVec_of_isometry _ (funMatrix_isometry both_injective) _).trans (V.boxM h σ).nsq_adv
  have emb : (V.boxM h σ).Emb ((withIdle V V.otherQubits).box (wf_widen h) ⟨_, unit⟩) both := by
    refine (fun zero acts => ⟨both_injective, zero, acts, rfl, rfl, acts⟩) (BitVec.eq_of_getElem_eq fun i hi => ?_)
      fun x => .of_pull (Function.injective_id.prodMap both_injective) (Function.injective_id.prodMap both_injective)
        (((withIdle V V.otherQubits).box (wf_widen h) (Common.QuantumCircuit.blank _)).unitary x)
        ((V.boxM h σ).unitary x) fun χ => funext fun ⟨y, v, u⟩ => ?_
    · have zero (i : Fin (V.otherQubits + V.otherQubits)) :
          Fin.append ((0 : BitVec V.otherQubits)[·]) ((0 : BitVec V.otherQubits)[·]) i = false := by
        induction i using Fin.addCases
        exacts [(Fin.append_left ..).trans (by simp), (Fin.append_right ..).trans (by simp)]
      exact (congrFun (bits_both (0, 0)) ⟨i, hi⟩).trans ((zero _).trans (BitVec.getElem_zero hi).symm)
    refine (congrFun (mulVec_widen h x χ u) (y, v)).trans ((Fintype.sum_prod_type _).trans
      (.trans (Finset.sum_congr rfl fun y' _ => ?_) (Fintype.sum_prod_type _).symm))
    refine .trans (Finset.sum_congr rfl fun v' _ => ?_) (Fintype.sum_prod_type _).symm
    have entry k := HBox.dir_purify (V.box h V.blank) 0 σ.sum_nsq_part false x y v u y' v' k
    refine .symm ((Finset.sum_eq_single u (fun k _ hk => ?_) (by simp)).trans ?_)
    · exact mul_eq_zero_of_left ((entry k).trans (ite_eq_right hk.symm)) _
    · exact congrArg (· * _) ((entry u).trans (ite_eq_left rfl))
  refine ⟨wf_widen h, ⟨_, unit⟩, fun v v' => .trans (Finset.sum_congr rfl fun u _ => ?_) (σ.sum_part v v'),
    funext fun x =>
      (Common.QuantumCircuit.lawFrom_box _ _ x).symm.trans ((emb.law x).trans (Common.QuantumCircuit.law_boxM h σ x))⟩
  exact congrArg₂ (· * star ·) (funMatrix_mulVec_apply both_injective _ (v, u))
    (funMatrix_mulVec_apply both_injective _ (v', u))

private theorem poly_withIdle {G : Type} [Gates G] [Enc G] {Γ : Ctx} {V : Γ.ι → Common.QuantumCircuit G}
    (h : Poly Γ V) :
    Poly Γ fun i => withIdle (V i) (V i).otherQubits := by
  refine (h.circuit_a.mk (h.circuit_o.mk ((h.circuit_w.un_add h.circuit_w).mk h.circuit_steps))).of_enc fun i =>
    congrArg (fun t => _ ⫶ _ ⫶ _ ⫶ t) ?_
  simp only [enc_eq_list, List.map_map]
  refine congrArg BinaryTree.list (List.map_congr_left fun s _ => ?_)
  rcases s with g | q
  · change _ ⫶ _ ⫶ enc (List.ofFn _) = _ ⫶ _ ⫶ enc (List.ofFn _)
    simp only [enc_eq_list, List.map_ofFn]
    rfl
  · rfl

/-- Lemma 19.4 for mixed advice: the advice is replaced by a purification. -/
theorem exists_mixedDecoder (kit : Kit) (𝒢 : GateSet) (fits : kit.Fits 𝒢) :
    ∃ᵈ (s : Machine.Source) (s' : Machine.Source) (C : ℕ) (e : ℕ), MixedDecoder 𝒢 s.plain s'.plain C e := by
  obtain ⟨s, s', C, e, D, S, fp, fp', pure⟩ :=
    exists_decoderBy kit 𝒢 fits (pad := fun V => withIdle V V.otherQubits) poly_withIdle fun _ h =>
      ⟨wf_widen h, rfl, rfl⟩
  refine ⟨s, s', C, e, D, S, fp, fp', fun k l t j d V hV => ?_⟩
  obtain ⟨chained, size, ea, eo, coin, reg, wf, unitary, formed, inj, copied, ⟨ρ, work, carries, asks⟩, law⟩ :=
    pure k l t j d V hV
  choose φ purifying same using fun σ => (purifies fits V σ hV).2
  refine ⟨chained, size, ea, eo, coin, reg, wf, unitary, formed, inj, copied,
    ⟨ρ, work, carries, fun σ => same σ ▸ asks (φ σ)⟩, fun σ => ?_⟩
  obtain ⟨_, rfl, law⟩ := law (φ σ)
  exact ⟨_, purifying σ, same σ ▸ law⟩

end QL.P02
