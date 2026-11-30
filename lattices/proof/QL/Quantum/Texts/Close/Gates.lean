/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Texts.Gates.Up
import QL.Quantum.Listing.Words.Within
public import QL.Quantum.GateSets.Words.Compile
public import QL.Quantum.Texts.Close.Words
import QL.Quantum.Texts.Calls.Obeys
import QL.Quantum.Texts.Basic
import QL.Quantum.Texts.Calls.Relay

/-! # A given circuit over a set of gates as a unit over the gates of the machine -/

public section

namespace QL

open Common Function

variable {a o a' o' w r : ℕ} {ε : ℝ}

theorem Common.PolyQuantumProgram.FollowsOver.mono {G α β : Type} [Gates G] [Gates.Matrices G] [Enc α] [Enc β]
    {P : PolyQuantumProgram} {C : QuantumCircuit G} {u : ℕ} {x : α} {A : Printed (Option β)} {ε' : ℝ}
    (h : P.FollowsOver ε C u x A) (le : ε ≤ ε') :
    P.FollowsOver ε' C u x A :=
  have ⟨s, ⟨𝓢, N, δ, total, rest⟩, run⟩ := h
  ⟨s, ⟨𝓢, N, δ, total.trans (by gcongr), rest⟩, run⟩

/-- A program that follows the algorithm with the gates of `C` spelled out. -/
theorem Common.PolyQuantumProgram.FollowsOver.of_spelt {G α β : Type} [Gates G] [Gates.Matrices G] [Enc α] [Enc β]
    {P : PolyQuantumProgram} {C : QuantumCircuit G} {u L : ℕ} {x : α} {A : Printed (Option β)}
    (h : ∃ (𝓢 : Socket a o) (s : Script _),
      A.spelt C (2⁻¹ ^ (L + ((bitsOf x).length + u))) 𝓢 s ∧ P.Executes s.circuit u x s.text) :
    P.FollowsOver (2⁻¹ ^ L) C u x A := by
  obtain ⟨_, s, ⟨𝓢, N, δ, total, rest⟩, run⟩ := h
  refine ⟨s, ⟨𝓢, N, δ, total.trans_eq ?_, rest⟩, run⟩
  rw [pow_add _ L, div_eq_mul_inv, inv_pow _ (_ + _)]

/-- Units with the same wires that are close give close jobs. -/
private theorem HJob.tv_law_fill [HMode] {D D' : HCirc (Fin a ⊕ Fin o ⊕ Fin w) (Fin r)}
    (h : (HUnit.mk w r D : HUnit a o).WF a' o') (h' : (HUnit.mk w r D' : HUnit a o).WF a' o') {β : HBox a' o'}
    (close : HCirc.Close β ε D' D) {J : HJob} (wf : J.WF a o) :
    (J.law (HUnit.box _ h' β)).totalVariation (J.law (HUnit.box _ h β)) ≤ J.calls * ε := by
  have piece (g : HGate (Fin J.w) (Fin J.r)) (wf : g.WF a o) :
      HCirc.Close β (g.flag.toList.length * ε) (HUnit.piece ⟨w, r, D'⟩ g) (HUnit.piece ⟨w, r, D⟩ g) := by
    cases g with
    | call b ins outs k =>
      refine .mono (HCirc.Close.on ?_ (HUnit.place_injective (T := ⟨w, r, D⟩) wf.2) (Prod.mk_right_injective _))
        (by simp [HGate.flag] : ε ≤ _)
      cases b
      exacts [close, close.adj h.wf h'.wf]
    | _ => exact .refl (by simp [HGate.flag])
  have pieces := HCirc.Close.flatMap (F := HUnit.piece ⟨w, r, D⟩) (F' := HUnit.piece ⟨w, r, D'⟩) fun g hg =>
    have wf := HCirc.All.unroll wf g hg
    ⟨HUnit.wf_piece wf h, HUnit.wf_piece wf h', piece g wf⟩
  have total : (J.gates.unroll.map fun g => g.flag.toList.length * ε).sum = J.calls * ε := by
    simp [calls, HCirc.calls, HCirc.flags, List.filterMap_eq_flatMap_toList, List.sum_map_mul_right, comp_def]
  have unroll (T : HUnit a o) := (HCirc.unroll_fill (C := J.gates) (T := T)).trans HCirc.unroll_flatMap.symm
  have filled := ((total ▸ pieces :).congr (unroll ⟨w, r, D'⟩) (unroll ⟨w, r, D⟩)).on
    (HUnit.wire_injective (T := ⟨w, r, D⟩)) finProdFinEquiv.injective
  rw [← law_fill wf h, ← law_fill wf h', law_eq, law_eq]
  exact (PMF.tv_map_le ..).trans ((PMF.tv_map_le ..).trans (filled.tv_law (wf.fill h) (wf.fill h') _))

private theorem HJob.Bare.calls {J : HJob} (h : J.Bare) : J.calls = 0 :=
  List.length_eq_zero_iff.2 (List.filterMap_eq_nil_iff.2 fun g hg => by
    have bare := HCirc.All.unroll h g hg
    cases g <;> first | rfl | exact bare.elim)

/-- The unit `U` in the place of the box `β`, for jobs with at most `k` calls. -/
private theorem Alg.DistWithin.of_near [HMode] {α : Type} {t : Alg holeSig α} {U : HUnit a o} {hU : U.WF a' o'}
    {β : HBox a o} {β' : HBox a' o'} {n k : ℕ} {s : NNReal} {μ} (jobs : t.events (.on holeAns) ≤ n)
    (wf : t.Asks holeAns (HJob.WF a o)) (calls : ∀ J, t.Asked holeAns J → J.calls ≤ k)
    (near : ∀ J : HJob, J.WF a o → (J.law (U.box hU β')).totalVariation (J.law β) ≤ J.calls * ε)
    (total : n * (k * ε) ≤ s) (law : (t.subst (Hole.fill U)).Dist (holeLaws β') μ) (hε : 0 ≤ ε := by positivity) :
    t.DistWithin β s μ := by
  let O (J : HJob) := if J.calls ≤ k then J.law (U.box hU β') else J.law β
  let N : β.Noise := by
    refine ⟨k * ε, O, fun J l => ?_, fun J hJ => ?_, fun J hJ bare => ?_⟩ <;> unfold O <;> split
    exacts [HJob.length_of_law, HJob.length_of_law, (near J hJ).trans (by gcongr),
      (PMF.tv_self _).trans_le (by positivity), PMF.eq_of_tv_le_zero ((near J hJ).trans_eq (by simp [bare.calls])), rfl]
  refine ⟨N, HBox.Noise.within_of_events jobs total, fun f => .trans ?_ (law f)⟩
  rw [Alg.wp_subst]
  refine (Alg.wp_congr_fn ((Laws.good ..).mono N.holeAns_of_laws) (fun J asked => funext fun g => ?_) f).symm
  rw [Hole.fill, HJob.wp_run, HJob.law_fill (wf J asked) hU]
  simp [Laws.fn, HBox.Noise.laws, Laws.one, N, O, calls J asked]

variable {G : Type} [Gates G] [Spelling G]

/-- The gates of `C`, with the words `R g` for the foreign gates. -/
private def Common.QuantumCircuit.spelt (C : Common.QuantumCircuit G) (R : ∀ g : G, List (Placed (Gates.arity g))) :
    HCirc (Fin C.inputQubits ⊕ Fin C.outputQubits ⊕ Fin C.otherQubits) (Fin 0) :=
  (C.unit.job.up R).gates.on (Hole.wires C.inputQubits C.outputQubits C.otherQubits).symm id

variable [Gates.Matrices G] [Gates.Lawful G] {E : HEnv} [sound : Spelling.Sound G E] (mode' : HMode) (ph : Phase)
  [Hosts G (mode := mode') (ph := ph)] {p : Prop} (le : (HMode.bare p).Le mode')
include sound ph mode'

omit [Gates.Lawful G] in
/-- Each gate has become a word over the gates of the machine. -/
private theorem exists_words (C : Common.QuantumCircuit G) {R : ∀ g : G, List (Placed (Gates.arity g))} {δ : ℝ}
    (hδ : 0 ≤ δ) (near : ∀ g, NearUpToPhase δ (Gates.Matrices.mat g) (circuitOperator (R g))) :
    ∃ l : List (ℝ × _), List.Forall₂ (fun g w => Placed.Within w.1 [g] w.2) C.gates l ∧
      (l.map (·.1)).sum = C.unit.job.gates.count * δ ∧ (C.spelt R).unroll =
        ((l.map (·.2)).flatten.flatMap Placed.hgates).map
          (HGate.map (Hole.wires C.inputQubits C.outputQubits C.otherQubits).symm id) := by
  let piece (g : Placed (C.inputQubits + C.outputQubits + C.otherQubits) G) := g.gates.flatMap (Gate.up R)
  have wf (g : Placed (C.inputQubits + C.outputQubits + C.otherQubits) G) :
      g.gates.WF (al := .both mode'.ext) (ph := .all) :=
    fun γ hγ => (Hosts.gates (ph := ph) g γ hγ).mono fun _ => trivial
  let _ := Phase.all
  have plain g : Circ.WF (piece g) := .flatMap fun γ hγ => (wf g γ hγ).up
  have native g : ((piece g).flatMap (·.placed)).flatMap Placed.gates = piece g := by
    rw [List.flatMap_assoc]
    refine (List.flatMap_congr fun k hk => ?_).trans (List.flatMap_singleton' _)
    obtain ⟨k₀, h₀, low⟩ := List.mem_flatMap.1 hk
    refine (plain g k hk).gatesOf_native ((Spelling.mem_gates h₀).1.up k low) ?_
    have := plain g k hk
    cases k <;> first | rfl | exact this.1.elim
  have gates : C.unit.job.gates.unroll = C.gates.flatMap (Placed.hgates (ρ := Fin 0)) := by
    refine (congrArg _ ((HCirc.on_on ..).trans (.trans (congrArg (HCirc.on _ · _) ?_) (HCirc.on_id _)))).trans
      HCirc.unroll_of
    exact funext (Hole.wires C.inputQubits C.outputQubits C.otherQubits).apply_symm_apply
  refine ⟨C.gates.map fun g => ((g.hgates (ρ := Fin 0)).length * δ, (piece g).flatMap (·.placed)), ?_, ?_, ?_⟩
  · refine List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun g _ => Placed.within_iff.2 ?_)
    have words := NearUpToPhase.wordProd (l := g.gates) fun γ hγ => letI := E
      ⟨((wf g γ hγ).up (R := R) (al' := .both ⊥)).isUnitary, (wf g γ hγ).isUnitary, (wf g γ hγ).near_up near hδ⟩
    rw [← wordProd_flatMap] at words
    replace words : NearUpToPhase _ (@gatesOp E _ _ _ (piece g)) (@gatesOp E _ _ _ g.gates) := words
    rw [(plain g).gatesOp_own, ← native, Placed.gatesOp_one (wf g)] at words
    have moved := (NearUpToPhase.submatrix_iff (Crypto.bitsEquiv _) (Crypto.bitsEquiv _)).2 words
    rw [Elem.circuitOp_eq_gatesOp]
    simpa [circuitOperator, Placed.hgates, Matrix.submatrix_submatrix] using! moved
  · rw [HCirc.count_eq, show C.unit.job.gates.unroll.length = _ from (congrArg _ gates).trans List.length_flatMap]
    simp only [List.map_map, comp_def, List.sum_map_mul_right, Nat.cast_list_sum]
    rfl
  · refine (HCirc.unroll_on ..).trans (congrArg _ (HCirc.unroll_replace.trans ?_))
    refine (congrArg _ gates).trans (List.flatMap_assoc.trans ?_)
    have lifted g : (Placed.hgates (ρ := Fin 0) g).flatMap (HGate.lift (Gate.up R)) =
        ((piece g).flatMap (·.placed)).flatMap Placed.hgates :=
      (List.flatMap_map ..).trans (List.map_flatMap.symm.trans ((congrArg _ (native g).symm).trans List.map_flatMap))
    simp only [List.map_map, comp_def, ← List.flatMap_def, List.flatMap_assoc (l := C.gates)]
    exact List.flatMap_congr fun g _ => lifted g

include le

/-- The given circuit as a unit over the gates of the machine. -/
private theorem relay_spelt {C : Common.QuantumCircuit G} (wf : C.WellFormed)
    {R : ∀ g : G, List (Placed (Gates.arity g))} {δ : ℝ} (hδ : 0 ≤ δ)
    (near : ∀ g, NearUpToPhase δ (Gates.Matrices.mat g) (circuitOperator (R g)))
    (total : C.unit.job.gates.count * δ ≤ ε) :
    letI := HMode.bare p; letI := Phase.all
    ∃ h : (Hole.relay (C.spelt R)).WF 0 0,
      Builds 0 0 (fun _ _ _ a o 𝓢 => ∃ (ha : a = C.inputQubits) (ho : o = C.outputQubits), C.Spelt ε (ha ▸ ho ▸ 𝓢))
        (Hole.relay (C.spelt R)) ∧
        ∀ (β : HBox 0 0) (J : HJob), J.WF C.inputQubits C.outputQubits →
          (J.law ((Hole.relay (C.spelt R)).box h β)).totalVariation (J.law (C.box wf C.blank)) ≤ J.calls * ε := by
  have unit : C.unit.WF (mode := mode') (ph := .all) 0 0 :=
    (letI := ph; wf.unit 0 0).mono .refl fun _ => trivial
  let _ := Phase.all
  have native : (C.spelt R).WF (mode := .bare p) 0 0 :=
    have words := unit.job.up_idle (R := R) rfl (.bare p)
    letI := HMode.bare p; HCirc.WF.on words (Equiv.injective _) injective_id
  have h := letI := HMode.bare p; Hole.wf_relay native
  have exact := Hole.wf_relay unit.wf
  have close (β : HBox 0 0) : HCirc.Close (β.over E) ε (Hole.relay (C.spelt R)).gates (Hole.relay
      C.unit.gates).gates := by
    have gates : HCirc.Close _ ε _ _ := (HCirc.Close.lift (β := β.over E) unit.job (fun _ => hδ) fun γ hγ =>
      have wf := HCirc.All.unroll unit.job _ hγ; ⟨Gate.WF.up wf, Gate.WF.near_up near hδ wf⟩).mono
        (le_trans (by simp [HCirc.count_eq]) total)
    have back := (gates.on (Hole.wires C.inputQubits C.outputQubits C.otherQubits).symm.injective injective_id).congr
      (C' := C.unit.gates) rfl
      (congrArg _ ((HCirc.on_on ..).trans ((congrArg (C.unit.gates.on · _)
        (funext (Hole.wires C.inputQubits C.outputQubits C.otherQubits).symm_apply_apply)).trans (HCirc.on_id _))).symm)
    exact ((HCirc.Close.append (.refl le_rfl) (back.on Hole.inner_injective injective_id) Hole.wf_prepare
      ((native.mono le).on Hole.inner_injective injective_id)).append (.refl le_rfl)
        (HCirc.all_append.2 ⟨Hole.wf_prepare, unit.wf.on Hole.inner_injective injective_id⟩) Hole.wf_prepare.adj).mono
          (by simp)
  have emb (β : HBox 0 0) : ∃ e, (C.box wf C.blank E).Emb ((Hole.relay C.unit.gates).box exact (β.over E)) e :=
    letI := ph; QuantumCircuit.emb_relay wf rfl
  obtain ⟨l, words, sum, spelt⟩ := exists_words mode' ph C hδ near
  refine ⟨h, fun 𝓑 _ => (letI := HMode.bare p; Hole.carries_relay spelt).elim fun e carries =>
    ⟨_, e, carries, rfl, rfl, l, words, sum.trans_le total, rfl⟩, fun β J hJ => ?_⟩
  obtain ⟨e, emb⟩ := emb β
  have near := HJob.tv_law_fill exact (h.mono le) (close β) (hJ.mono le)
  rw [emb.job_law (hJ.mono le)] at near
  have words : J.law ((Hole.relay (C.spelt R)).box (h.mono le) (β.over E)) = _ :=
    letI := HMode.bare p; (congrArg J.law (HUnit.box_over h nofun)).trans (hJ.law_over nofun)
  have gates : J.law (C.box wf C.blank E) = J.law (C.box wf C.blank) :=
    letI := HMode.bare p; hJ.law_over (β := C.box wf C.blank) nofun
  exact words ▸ gates ▸ near

variable [Enc G] [Spelling.Polys G] [Gates.Compiled G] {ι : Type} {u N c L : ι → ℕ} {α γ : ι → Type} [∀ i, Enc (α i)]
  [∀ i, Enc (γ i)] {x : ∀ i, α i} {t : ∀ i, Alg holeSig (Option (γ i))} {C : ι → Common.QuantumCircuit G}

/-- The algorithm `T` computes the circuit over `G` once, replaces its gates by words over the gates of the machine, and
puts these in the place of the calls; `N'` is a bound for the steps that is computed. -/
theorem HFast.exists_relayed
    (h : HFast ((told u x).ext _ fun i D => D = C i) (mode := .bare p) (ph := .all) (fun j => (C j.1).inputQubits)
      (fun j => (C j.1).outputQubits) (fun j => N j.1) (fun j => c j.1) fun j => t j.1)
    (hL : PolyU (told u x) L) {N' : ι → ℕ} (hN : Poly (told u x) N') (bound : ∀ i, N i ≤ N' i)
    (known : Poly (told u x) C) (wf : ∀ i, (C i).WellFormed) :
    letI := HMode.bare p; letI := Phase.all
    ∃ (c' : ι → ℕ) (T : ∀ i, Alg holeSig (Option (γ i))), HFast (told u x) (fun _ => 0) (fun _ => 0) N' c' T ∧ ∀ i,
      (∃ μ, (t i).DistWithin ((C i).box (wf i) (C i).blank) (2⁻¹ ^ L i) μ ∧
        ∀ ν, Alg.Below (T i) (holeLaws (QuantumCircuit.empty.box QuantumCircuit.wf_empty QuantumCircuit.empty.blank))
          ν → ν = μ) ∧
      ∀ A, Follows (C i).inputQubits (C i).outputQubits A (t i) →
        Follows 0 0 (A.spelt (C i) (2⁻¹ ^ (L i + ((bitsOf (x i)).length + u i)))) (T i) := by
  obtain ⟨_, _, up, words⟩ := Gates.Compiled.exists_compiles (G := G)
  let _ := HMode.bare p
  let _ := Phase.all
  let Γ := (told u x).ext (fun _ => Common.QuantumCircuit G) fun i V => V = C i
  let at' i : Γ.ι := ⟨i, C i, rfl⟩
  have hC : Poly Γ fun z => C z.1 := Poly.var.congr fun z => z.2.2
  have short : Small (told u x) (fun _ => Common.QuantumCircuit G) fun i V => V = C i := known.small
  obtain ⟨_, hE, events⟩ := h.events
  obtain ⟨_, hE, events_le⟩ := hE.of_ext short
  obtain ⟨n, hn, n_le⟩ := (QCtx.Ok.given).unary _ hE
  have jobs i := (events (at' i)).trans (Nat.cast_le.2 ((events_le i _ rfl).trans (n_le i)))
  obtain ⟨_, hm, cost⟩ := h.cost_le
  obtain ⟨m, hm, cost_le⟩ := hm.of_ext short
  obtain ⟨m₁, hm₁, m_le⟩ := (QCtx.Ok.given).unary _ hm
  let k i := N' i * m₁ i
  have hk : Poly (told u x) k := hN.nat_mul hm₁.toPoly
  have steps i : N i * m i ≤ k i := Nat.mul_le_mul (bound i) (m_le i)
  have inp : Poly (told u x) fun i => (UnaryNumber.mk (u i), x i) := .given
  let more i := (bitsOf (x i)).length + u i
  let digits i := L i + (n i).size + more i + (k i).size
  let R i := up (digits i + (C i).unit.job.gates.count.size)
  have job : Poly Γ fun z => (C z.1).unit.job := hC.circuit_unit.hunit_job hC.circuit_unit_mass
  have hd : PolyU (told u x) digits :=
    ((hL.un_add hn.toPoly.un_size).un_add (inp.snd.bitsOf.un_length.un_add inp.fst)).un_add hk.un_size
  have word : Poly (Γ.all fun _ => G) fun z => R z.1.1 z.2.1 :=
    words.poly_up (hd.weaken.un_add job.hjob_gates.hcirc_count.un_size).weaken .var
  obtain ⟨m', hm', size⟩ := job.cost_hjob_up (R := fun z : Γ.ι => R z.1) word
  obtain ⟨hU, small⟩ := Hole.poly_relay hC.circuit_a hC.circuit_o hC.circuit_w
    (D := fun z : Γ.ι => (C z.1).spelt (R z.1))
    ((Poly.hjob_up_words words hd.weaken job).hjob_gates.hcirc_on
      (.hole_wires_symm hC.circuit_a.toPoly.weaken hC.circuit_o.toPoly.weaken .var) .var)
    ((hm'.mul ((PBd.const 2).mul hC.cost_circuit_unit)).of_le fun i => (HCirc.cost_on ..).trans_le
      ((Nat.le_add_left ..).trans ((size i).trans (Nat.mul_le_mul_left _
        (by simp [HJob.cost, HUnit.job, HUnit.cost]; omega)))))
  have total i : n i * (2⁻¹ : ℝ) ^ (L i + (n i).size + more i) ≤ 2⁻¹ ^ (L i + more i) :=
    Nat.add_right_comm .. ▸ mul_half_pow_add_size_le le_rfl _
  choose unit builds near using fun i => relay_spelt (E := E) mode' ph le (wf i) (R := R i) (by positivity)
    (words.near_up _) (mul_half_pow_add_size_le le_rfl (digits i))
  have filled := h.fill hU small fun z => unit z.1
  have fast : HFast (told u x) (fun _ => 0) (fun _ => 0) N (fun i => c i * (Hole.relay ((C i).spelt (R i))).calls)
      fun i => (t i).subst (Hole.fill (Hole.relay ((C i).spelt (R i)))) := .share known fun _ => filled
  refine ⟨_, _, fast.mono (.const 1) (fun i => by simpa using bound i) fun _ => le_rfl,
    fun i => ⟨?_, fun A follows => ?_⟩⟩
  · let β := QuantumCircuit.empty.box QuantumCircuit.wf_empty QuantumCircuit.empty.blank
    obtain ⟨μ, below, only⟩ := filled.exists_law (at' i) β
    refine ⟨μ, .of_near (k := k i) (n := n i) (jobs i) (h.wf (at' i)) (fun J o => ?_) (near i β) ?_
      (filled.dist_of_below (i := at' i) below), only⟩
    · exact (HCirc.calls_le_cost.trans (Nat.le_add_left ..)).trans ((cost (at' i) J o).trans
        ((Nat.mul_le_mul_left _ (cost_le i _ rfl)).trans (steps i)))
    · refine le_trans (mul_le_mul_of_nonneg_left (mul_half_pow_add_size_le le_rfl _) (by positivity)) ?_
      simpa using (total i).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right ..))
  · refine ((follows.atMost (jobs i)).after (unit i) (builds i)).mono ?_
    rintro _ _ ⟨_, _, 𝓢, ⟨rfl, rfl, l, words, sum, spelt⟩, printed⟩
    exact ⟨𝓢, n i, _, total i, ⟨l, words, sum.trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right ..)), spelt⟩, printed⟩

/-- The closing on the quantum machine: the program computes a circuit over `G` from `x` and runs it. -/
theorem HFast.exists_runner_over [∀ i, Enc.Injective (γ i)]
    (h : HFast ((told u x).ext _ fun i D => D = C i) (mode := .bare p) (ph := .all) (fun j => (C j.1).inputQubits)
      (fun j => (C j.1).outputQubits) (fun j => N j.1) (fun j => c j.1) fun j => t j.1)
    (hL : PolyU (told u x) L) (hN : PBd (told u x) N) (hC : Poly (told u x) C) (wf : ∀ i, (C i).WellFormed) :
    ∃ᵈ s : MadeQ, ∀ i, (∃ μ, @Alg.DistWithin _ _ _ (.bare p) .all (t i) ((C i).box (wf i) (C i).blank) (2⁻¹ ^ L i) μ ∧
      ∀ Φ, Φ μ → s.qalg.Returns (u i) (x i) Φ) ∧
      ∀ A, (letI := HMode.bare p; letI := Phase.all; Follows (C i).inputQubits (C i).outputQubits A (t i)) →
        s.qalg.FollowsOver (2⁻¹ ^ L i) (C i) (u i) (x i) A := by
  obtain ⟨N', hN', bound⟩ := (QCtx.Ok.given).unary _ hN
  obtain ⟨_, T, fast, spec⟩ := HFast.exists_relayed mode' ph le h hL hN'.toPoly bound hC wf
  let _ := HMode.bare p
  obtain ⟨s, H⟩ := fast.exists_obeying (C := fun _ => .empty) hN'.bd (.const _) fun _ => QuantumCircuit.wf_empty
  refine ⟨s, fun i => ⟨?_, fun A follows => .of_spelt ((H i).2 _ ((spec i).2 A follows))⟩⟩
  obtain ⟨μ, within, only⟩ := (spec i).1
  exact ⟨μ, within, fun Φ hΦ => (H i).1 Φ fun ν law => only ν law ▸ hΦ⟩

end QL
