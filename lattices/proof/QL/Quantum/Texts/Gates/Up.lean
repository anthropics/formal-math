/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Texts.Gates.Down
public import QL.Quantum.GateSets.Words.Compile

/-! # Circuits over a set of gates as words in templates; foreign gates are replaced by gates of the machine -/

public section

namespace QL

open Crypto Matrix Ket VMW12 Function Gates

variable {a o n : ℕ}

section
variable {G : Type} [Gates G] [Spelling G]

/-! ## Down -/

/-- The compiler gives the words for the T gate. -/
theorem TWords.of_compiled (G : Type) [Gates G] [Spelling G] [Gates.Matrices G] [Enc G] {E : HEnv} [Spelling.Sound G E]
    [Spelling.Polys G] [Compiled G] [HMode] [Phase] [Hosts G] : TWords E := by
  obtain ⟨s, down, _, h⟩ := Compiled.exists_compiles (G := G)
  refine ⟨s, fun t => (down t).flatMap Placed.gates, h.spare,
    fun ht => (h.poly_down ht).list_flatMap Poly.var.placed_gates, fun t =>
      ⟨List.forall_mem_flatMap.2 fun p _ => Hosts.gates p, List.forall_mem_flatMap.2 fun p _ _ hg =>
        (Spelling.mem_gates hg).1, ?_⟩⟩
  have tee := Elem.onQubits_eq ⟨.t, fun _ => (0 : Fin (s + 1)), injective_of_subsingleton (α := Fin 1) _⟩
  rw [Placed.gatesOp_gates (List.forall_mem_flatMap.2 fun p _ => Hosts.gates p), ← NearUpToPhase.submatrix_iff
    (bitsEquiv _)
    (bitsEquiv _)]
  have near := (h.near_down t).symm
  rw [show onQubits Crypto.Gate.t.mat (fun _ => 0) = _ from tee] at near
  simpa [Elem.gatesOf, gatesOp, wordProd, Gate.op] using near

/-! ## Up -/

variable {R : ∀ g : G, List (Placed (arity g))}

/-- The circuit `R g` on the qubits of the gate `g`. -/
@[expose] def Placed.up (R : ∀ g : G, List (Placed (arity g))) (p : Placed n G) : Circ (Fin n) :=
  Circ.on ((R p.gate).flatMap Elem.gatesOf) p.qubit

/-- A foreign gate becomes a circuit over the gates of the machine. -/
@[expose] def Gate.up (R : ∀ g : G, List (Placed (arity g))) : Gate (Fin n) → Circ (Fin n)
  | ext f b ins outs => ((ext f b ins outs).placed G).flatMap (Placed.up R)
  | g => [g]

/-- The job with circuits over the gates of the machine for its foreign gates. -/
@[expose, reducible] def HJob.up (R : ∀ g : G, List (Placed (arity g))) (J : HJob) : HJob :=
  ⟨J.w, J.r, J.gates.replace (HGate.lift (Gate.up R))⟩

omit [Spelling G] in
theorem Placed.mem_up {al} {p : Placed n G} {γ} (h : γ ∈ p.up R) : γ.WF (al := al) ∧ γ.Elem := by
  obtain ⟨γ, word, rfl⟩ := List.mem_map.1 h
  obtain ⟨q, -, word⟩ := List.mem_flatMap.1 word
  obtain ⟨wf, elem, -⟩ := Elem.mem_gatesOf (al := al) q word fun _ => trivial
  exact ⟨wf.map p.distinct, elem.map _⟩

theorem Gate.WF.up {al al'} {γ : Gate (Fin n)} (wf : γ.WF (al := al)) : (γ.up R).WF (al := al') := by
  cases γ
  case ext => exact .flatMap fun _ _ _ h => (Placed.mem_up h).1
  all_goals exact List.forall_mem_singleton.2 wf

theorem Gate.Elem.up {γ : Gate (Fin n)} (elem : γ.Elem) : ∀ γ' ∈ γ.up R, γ'.Elem := by
  cases γ
  case ext => exact List.forall_mem_flatMap.2 fun _ _ _ h => (Placed.mem_up (al := .both ⊥) h).2
  all_goals exact List.forall_mem_singleton.2 elem

theorem HJob.WF.up [mode : HMode] {J : HJob} (h : J.WF a o) : (J.up R).WF (mode := mode.over fun _ => False) a o :=
  HCirc.WF.lift (P := ⊤) h (fun _ _ _ _ => trivial) .refl fun _ wf _ => wf.up

/-- Without registers only gates of the machine are left. -/
theorem HJob.WF.up_idle [HMode] {J : HJob} (h : J.WF a o) (hr : J.r = 0) : ∀ m, (J.up R).WF (mode := m) a o := by
  have words := h.up (R := R)
  intro m b hb g hg
  have := words b hb g hg
  cases g with
  | gate => exact Gate.WF.le this id nofun
  | call _ _ _ k | zero k | swap _ k => exact (k.cast hr).elim0

variable [Gates.Matrices G] {E : HEnv} [Spelling.Sound G E] {β : HBox a o} {ε : ℝ}

omit [Spelling G] [Spelling.Sound G E] in
private theorem Placed.near_up (near : ∀ g, NearUpToPhase ε (Matrices.mat g) (circuitOperator (R g))) (p : Placed n G) :
    NearUpToPhase ε (@gatesOp E _ _ _ (p.up R)) (p.operator.submatrix (bitsEquiv n).symm (bitsEquiv n).symm) := by
  have wf : Circ.WF ((R p.gate).flatMap Elem.gatesOf) := .flatMap fun q _ => Elem.wf_gatesOf q
  have same : @gatesOp E _ _ _ (p.up R) = @gatesOp .trivial _ _ _ (p.up R) := (wf.on p.distinct).gatesOp_own
  have moved : p.up R = ((R p.gate).map (·.move p.distinct)).flatMap Elem.gatesOf := by
    rw [up, Circ.on, List.map_flatMap, List.flatMap_map]
    exact List.flatMap_congr fun q _ => Spelling.gates_on (G := Crypto.Gate) q p.distinct
  rw [same, moved, ← NearUpToPhase.submatrix_iff (bitsEquiv n) (bitsEquiv n), 
    ← show _ = (@gatesOp .trivial _ _ _ _).submatrix _ _ from Elem.circuitOp_eq_gatesOp _, circuitOp_move]
  simpa [Placed.operator, onQubits_eq_lift p.distinct] using ((near p.gate).lift _).symm

theorem Gate.WF.near_up (near : ∀ g, NearUpToPhase ε (Matrices.mat g) (circuitOperator (R g))) (hε : 0 ≤ ε) {al}
    {γ : Gate (Fin n)} (wf : γ.WF (al := al)) :
    NearUpToPhase ε (@gatesOp E _ _ _ (γ.up R)) (γ.op (ex := E)) := by
  cases γ
  case ext f b ins outs =>
    have op : (ext f b ins outs).op (ex := E) = (circuitOperator ((ext f b ins outs).placed G)).submatrix
        (bitsEquiv n).symm (bitsEquiv n).symm := ext_iff_mulVec.2 fun ψ => funext ((bitsEquiv n).surjective.forall.2
      fun y => by
        rw [Gate.op_mulVec (ex := _) wf, ← Spelling.Sound.placed (G := G) wf trivial nofun, submatrix_mulVec_equiv,
          Function.comp_apply, Equiv.symm_apply_apply]
        exact Placed.act_flatMap_gates ..)
    have few : ((ext f b ins outs).placed G).length ≤ 1 := Spelling.length_placed _
    rw [Gate.up, op]
    generalize (ext f b ins outs).placed G = l at few
    rcases l with _ | ⟨p, _ | _⟩
    · simpa [circuitOperator] using .refl hε
    · simpa [circuitOperator] using p.near_up near
    · simp at few
  all_goals simpa [Gate.up, gatesOp, wordProd] using .refl hε

theorem HJob.tv_law_up [HMode] (env : β.env = E) (near : ∀ g, NearUpToPhase ε (Matrices.mat g) (circuitOperator (R g)))
    (hε : 0 ≤ ε) {J : HJob} (wf : J.WF a o) : ((J.up R).law β).totalVariation (J.law β) ≤ J.gates.count * ε := by
  have total : (J.gates.unroll.map fun _ => ε).sum = J.gates.count * ε := by simp [HCirc.count_eq]
  have close : HCirc.Close β (J.gates.count * ε) (J.up R).gates J.gates :=
    total ▸ .lift wf (fun _ => hε) fun γ hγ =>
      have wf := HCirc.All.unroll wf _ hγ; ⟨wf.up, env ▸ wf.near_up near hε⟩
  rw [law_eq, law_eq]
  exact (PMF.tv_map_le ..).trans (close.tv_law wf (wf.up.mono ⟨id, nofun, fun _ => id⟩) _)

end

namespace Poly

variable {G : Type} [Gates G] [Spelling G] [Enc G] [Spelling.Polys G] {Γ : Ctx}
  {R : Γ.ι → ∀ g : G, List (Placed (arity g))} {J : Γ.ι → HJob}

private theorem hgate_up (hR : Poly (Γ.all fun _ => G) fun p => R p.1 p.2.1) :
    Poly (Γ.all fun i => HGate (Fin (J i).w) (Fin (J i).r)) fun p => p.2.1.lift (Gate.up (R p.1)) := by
  have placed {Δ : Ctx} {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) {p : ∀ j, Placed (J (φ j)).w G} (hp : Poly Δ p) :
      Poly Δ fun j => (p j).up (R (φ j)) :=
    ((hR.le (hφ.cut hp.placed_gate fun _ => trivial)).list_flatMap var.gatesOf).circ_on
      ((hp.placed_qubits.weaken.list_getElem_fin (h := by simp) var).congr (by simp))
  refine var.hgate_lift (var.gate_cases (F := fun (p : ((Γ.all _).ext _ _).ι) => Gate.up (R p.1.1))
    (G := fun _ γ => [γ]) (var.cons nil) ?_)
  exact (gate_placed (by poly)).list_flatMap (placed Ctx.Le.refl.ext⁺ var)

theorem hjob_up (hJ : Poly Γ J) (hR : Poly (Γ.all fun _ => G) fun p => R p.1 p.2.1) :
    Poly Γ fun i => (J i).up (R i) := by
  refine hJ.once ?_
  keep hJ
  exact hjob_mk (HJob.polyU_w hJ) (HJob.polyU_r hJ) (hJ.hjob_gates.hcirc_replace (hgate_up hR))

/-- The words are within `2⁻ᵗ` divided by the number of gates; the job and this precision are formed once. -/
theorem hjob_up_words [Gates.Matrices G] {s down up} (words : Gates.Compiles G s down up) {t : Γ.ι → ℕ}
    (precision : PolyU Γ t) (hJ : Poly Γ J) : Poly Γ fun i => (J i).up (up (t i + (J i).gates.count.size)) :=
  hJ.once fun hJ => Poly.once (precision.weaken.un_add hJ.hjob_gates.hcirc_count.un_size) fun digits =>
    hJ.weaken.hjob_up (words.poly_up digits.weaken var)

theorem cost_hjob_up (hJ : Poly Γ J) (hR : Poly (Γ.all fun _ => G) fun p => R p.1 p.2.1) :
    Γ.Bdd fun i m => ((J i).up (R i)).cost ≤ m * (J i).cost :=
  have ⟨m, hm, le⟩ := hJ.hjob_gates.cost_replace (hgate_up hR)
  ⟨_, hm.add (.const 1),
    fun i => (Nat.add_le_add_left (le i) _).trans
      (by rw [HJob.cost]; nlinarith [Nat.zero_le (m i * (2 * (J i).w + (J i).r))])⟩

end Poly

end QL
