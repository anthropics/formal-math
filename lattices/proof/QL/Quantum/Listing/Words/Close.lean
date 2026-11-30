/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Listing.Trusted.Given
public import QL.Ket.Distance.Operator

/-! # Templates that are close up to a global phase; replacement of gates by words -/

public section

namespace QL

open Crypto Quantum Matrix Ket Function
open scoped Kronecker

variable {ι κ ρ σ : Type} {a o n : ℕ}

namespace Circ

/-- The gates of `W` on the wires `l`, if their number fits. -/
@[expose] def place (l : List ι) (W : Circ (Fin n)) : Circ ι := if h : n = l.length then W.on (l[·.cast h]) else []

theorem place_eq {l : List ι} (W : Circ (Fin l.length)) : place l W = W.on l.get := dite_eq_left rfl

theorem forall_place {l : List ι} {W : Circ (Fin n)} {P : Gate ι → Prop}
    (h : ∀ (e : Fin n → ι), (∀ k, e k ∈ l) → (l.Nodup → e.Injective) → ∀ g ∈ W, P (g.map e)) :
    ∀ g ∈ place l W, P g := by
  unfold place
  split
  next len =>
    subst len
    exact List.forall_mem_map.2 (h _ (fun _ => List.getElem_mem _) List.nodup_iff_injective_get.1)
  next => nofun

theorem cost_place_le (l : List ι) (W : Circ (Fin n)) : (place l W).cost ≤ W.cost := by
  unfold place
  split
  exacts [(cost_on ..).le, Nat.zero_le _]

theorem WF.place {al ph} {W : Circ (Fin n)} (h : W.WF (al := al) (ph := ph)) {l : List ι} (hl : l.Nodup) :
    (place l W).WF (al := al) (ph := ph) := forall_place fun _ _ inj g hg => (h g hg).map (inj hl)

end Circ

namespace HCirc

variable {R : HGate ι ρ → List (HGate ι ρ)} {C C' D D' : HCirc ι ρ}
  [DecidableEq ι] [DecidableEq ρ] [Fintype ι] [Fintype ρ] {β : HBox a o} {ε ε' : ℝ}

/-- Up to a global phase, `D` acts as `C` with an error of at most `ε` in operator norm. -/
abbrev Close (β : HBox a o) (ε : ℝ) (D C : HCirc ι ρ) : Prop := NearUpToPhase ε (D.mat β) (C.mat β)

theorem Close.congr (h : Close β ε D C) (hD : D'.unroll = D.unroll) (hC : C'.unroll = C.unroll) : Close β ε D' C' := by
  simpa only [Close, mat, act_congr β hD, act_congr β hC] using h

/-- What is close on some wires and registers is close whatever the others hold. -/
theorem Close.on [DecidableEq κ] [DecidableEq σ] [Fintype κ] [Fintype σ] (h : Close β ε D C) {e : ι → κ} {f : ρ → σ}
    (he : e.Injective) (hf : f.Injective) : Close β ε (D.on e f) (C.on e f) := by
  simpa only [Close, mat_on he hf] using h.lift _

/-- Circuits are as close as their operators. -/
theorem close_small {al al' ph ph'} {C D : Circ ι} (hD : D.WF (al := al) (ph := ph))
    (hC : C.WF (al := al') (ph := ph')) :
    Close β ε (small D : HCirc ι ρ) (small C) ↔
      NearUpToPhase ε (@gatesOp β.env _ _ _ D) (@gatesOp β.env _ _ _ C) := by
  have mat {al ph} {C : Circ ι} (h : C.WF (al := al) (ph := ph)) :
      (small C : HCirc ι ρ).mat β = @gatesOp β.env _ _ _ C ⊗ₖ 1 :=
    ext_iff_mulVec.2 fun ψ => funext fun p => by
      rw [mat_mulVec, kronecker_one_mulVec_apply, h.gatesOp_mulVec (ex := _)]
      exact act_gates ..
  rw [Close, mat hD, mat hC, NearUpToPhase.kronecker_one_iff]

variable [HMode] [Phase]

theorem Close.append (h : Close β ε D C) (h' : Close β ε' D' C') (wf : C.WF a o) (wf' : D'.WF a o) :
    Close β (ε + ε') (D ++ D') (C ++ C') := by
  simpa only [Close, mat_append] using h.mul h' (wf'.isUnitary_mat β) (wf.isUnitary_mat β)

theorem Close.adj (h : Close β ε D C) (wf : C.WF a o) (wf' : D.WF a o) : Close β ε D.adj C.adj := by
  simpa only [Close, wf.mat_adj, wf'.mat_adj] using NearUpToPhase.adj h

/-- The errors of the parts add up. -/
theorem Close.flatMap {X : Type} {l : List X} {F F' : X → HCirc ι ρ} {err : X → ℝ}
    (h : ∀ x ∈ l, (F x).WF a o ∧ (F' x).WF a o ∧ Close β (err x) (F' x) (F x)) :
    Close β (l.map err).sum (l.flatMap F') (l.flatMap F) := by
  simpa only [Close, mat_flatMap] using NearUpToPhase.wordProd fun x hx =>
    ⟨(h x hx).2.1.isUnitary_mat β, (h x hx).1.isUnitary_mat β, (h x hx).2.2⟩

theorem Close.replace {err : HGate ι ρ → ℝ} (wf : C.WF a o)
    (h : ∀ g ∈ C.unroll, (of (R g)).WF a o ∧ Close β (err g) (of (R g)) (of [g])) :
    Close β (C.unroll.map err).sum (C.replace R) C :=
  (flatMap fun g hg => ⟨all_of.2 (List.forall_mem_singleton.2 (wf.unroll g hg)), h g hg⟩).congr
    (by simp [unroll_replace, unroll_flatMap]) (by simp [unroll_flatMap])

theorem Close.lift {f : Gate ι → Circ ι} {err : HGate ι ρ → ℝ} (wf : C.WF a o) (pos : ∀ g, 0 ≤ err g)
    (h : ∀ γ, .gate γ ∈ C.unroll → (f γ).WF (al := .both HMode.ext) ∧
      NearUpToPhase (err (.gate γ)) (@gatesOp β.env _ _ _ (f γ)) (γ.op (ex := β.env))) :
    Close β (C.unroll.map err).sum (C.replace (HGate.lift f)) C :=
  .replace wf fun g hg => by
    cases g
    · exact ⟨all_of.2 (List.forall_mem_map.2 (h _ hg).1), (close_small (h _ hg).1
        (List.forall_mem_singleton.2 (wf.unroll _ hg))).2 (by simpa [gatesOp, wordProd] using (h _ hg).2)⟩
    all_goals exact ⟨all_of.2 (List.forall_mem_singleton.2 (wf.unroll _ hg)), .refl (pos _)⟩

/-- Close templates have close laws. -/
theorem Close.tv_law (h : Close β ε D C) (wf : C.WF a o) (wf' : D.WF a o) (u) :
    (D.law β u).totalVariation (C.law β u) ≤ ε := by
  have run (C : HCirc ι ρ) : C.start β u = C.mat β *ᵥ _ := (mat_mulVec ..).symm
  rw [law, law, run, run]
  exact (PMF.tv_map_le ..).trans
    (h.tv_born_le (by simp [β.nsq_adv]) (run D ▸ wf'.nsq_start β u) (run C ▸ wf.nsq_start β u))

end HCirc

namespace Poly

variable {Γ : Ctx} {ι ρ : Γ.ι → Type} [∀ i, Enc (ι i)] [∀ i, Enc (ρ i)] {n : Γ.ι → ℕ}

omit [∀ i, Enc (ρ i)] in
theorem circ_place {l : ∀ i, List (ι i)} {W : ∀ i, Circ (Fin (n i))} (hn : Poly Γ n) (hl : Poly Γ l) (hW : Poly Γ W) :
    Poly Γ fun i => Circ.place (l i) (W i) :=
  .dite (hn.eq hl.list_length) (hW.weakenSub.circ_on (by poly)) nil

theorem hcirc_replace {R : ∀ i, HGate (ι i) (ρ i) → List (HGate (ι i) (ρ i))} {C : ∀ i, HCirc (ι i) (ρ i)}
    (hC : Poly Γ C) (hR : Poly (Γ.all fun i => HGate (ι i) (ρ i)) fun p => R p.1 p.2.1) :
    Poly Γ fun i => (C i).replace (R i) := by
  poly [HCirc.replace]

/-- The number of steps grows by a polynomial factor. -/
theorem cost_replace {R : ∀ i, HGate (ι i) (ρ i) → List (HGate (ι i) (ρ i))} {C : ∀ i, HCirc (ι i) (ρ i)}
    (hC : Poly Γ C) (hR : Poly (Γ.all fun i => HGate (ι i) (ρ i)) fun p => R p.1 p.2.1) :
    Γ.Bdd fun i m => ((C i).replace (R i)).cost ≤ m * (C i).cost := by
  obtain ⟨m, hm, le⟩ := (hR.cost_of.le Ctx.Le.refl.all).of_ext
    (Small.mem (hC.list_flatMap (f := fun _ b => b.2) var.snd))
  refine ⟨m, hm, fun i => HCirc.cost_replace_le fun g hg => ?_⟩
  have listed := HCirc.All.unroll (P := (· ∈ (C i).flatMap (·.2))) (fun b hb _ h => List.mem_flatMap.2 ⟨b, hb, h⟩) g hg
  have pos : 1 ≤ g.cost := by simpa [HCirc.cost] using HCirc.length_unroll_le (C := .of [g])
  exact (le i g listed).trans (Nat.le_mul_of_pos_right _ pos)

end Poly

end QL
