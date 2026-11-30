/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Poly.Tactic.Reuse.Keep
public import QL.Quantum.Listing.Trusted.ExpandCore
public import QL.Quantum.Ops.Calls.Kinds

/-! # Units and jobs with elementary gates -/

public section

namespace QL

variable {a o : ℕ}

/-- The programs are replaced by elementary gates, with ancilla wires after those of `T`. Outside this file the
definition is irreducible; a proof that needs the wires unseals it. -/
@[expose] def HUnit.expand {a' o' : ℕ} (T : HUnit a' o') : HUnit a' o' :=
  ⟨T.w + T.gates.anc, T.r, (T.gates.on (Sum.map id (Sum.map id (·.castAdd _))) id).expand
    ((List.finRange T.gates.anc).map fun k => .inr (.inr (k.natAdd _)))⟩

namespace HUnit

variable {a' o' : ℕ} {T : HUnit a' o'}

theorem nodup_added {w n : ℕ} :
    ((List.finRange n).map fun k => (.inr (.inr (k.natAdd w)) : Fin a' ⊕ Fin o' ⊕ Fin (w + n))).Nodup :=
  (List.nodup_finRange n).map (Sum.inr_injective.comp (Sum.inr_injective.comp (Fin.natAdd_injective ..)))

theorem wider_injective {w n : ℕ} :
    (Sum.map id (Sum.map id (·.castAdd n)) : Fin a' ⊕ Fin o' ⊕ Fin w → _).Injective :=
  Function.injective_id.sumMap (Function.injective_id.sumMap (Fin.castAdd_injective ..))

theorem wider_notMem {w n : ℕ} (i : Fin a' ⊕ Fin o' ⊕ Fin w) : Sum.map id (Sum.map id (·.castAdd n)) i ∉
    (List.finRange n).map fun k => (.inr (.inr (k.natAdd w)) : Fin a' ⊕ Fin o' ⊕ Fin (w + n)) := by
  rcases i with i | i | i <;> simp [Fin.ext_iff]; omega

theorem WF.expand [HMode] [Phase] (h : T.WF a o) : T.expand.WF a o :=
  ⟨(h.wf.on wider_injective Function.injective_id).expand nodup_added (HCirc.fresh_on wider_notMem _),
    (h.reads.on _ fun i e => by cases i <;> exact e).expand (List.forall_mem_map.2 fun _ _ => nofun)⟩

theorem elem_expand : T.expand.gates.All HGate.Elem := HCirc.elem_expand

theorem r_expand : T.expand.r = T.r := (rfl)

theorem uses_expand (T : HUnit a' o') :
    ∃ f : Fin T.r → Fin T.expand.r, f.Injective ∧ T.expand.gates.uses = T.gates.uses.map (Prod.map id f) :=
  ⟨id, Function.injective_id, HCirc.uses_expand.trans (HCirc.uses_on ..)⟩

theorem flags_expand : T.expand.gates.flags = T.gates.flags := by
  obtain ⟨f, -, uses⟩ := T.uses_expand
  rw [← HCirc.map_fst_uses, uses, List.map_map, ← HCirc.map_fst_uses]
  rfl

/-- A gate of the expansion is a controlled NOT or an elementary gate of the unit. -/
theorem mem_expand {g} (h : g ∈ T.expand.gates.unroll) :
    (∃ cs t, g = .ccx cs t) ∨ ∃ g' ∈ T.gates.unroll, g'.Elem ∧ ∃ e f, g = g'.map e f := by
  obtain ⟨_, hg, h⟩ := List.mem_flatMap.1 ((congrArg (g ∈ ·) HCirc.unroll_expand).mp h)
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 ((congrArg (_ ∈ ·) (HCirc.unroll_on ..)).mp hg)
  rcases g' with (_ | _ | _) | _ | _ | _
  case gate.xor =>
    obtain ⟨_, low, rfl⟩ := List.mem_map.1 h
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 low
    exact .inl ⟨_, _, rfl⟩
  all_goals exact .inr ⟨_, hg', trivial, _, id, List.mem_singleton.1 h⟩

/-- The gates that name a register are kept. -/
theorem countP_regs_expand :
    T.expand.gates.unroll.countP (!·.regs.isEmpty) = T.gates.unroll.countP (!·.regs.isEmpty) :=
  (HCirc.countP_expand fun _ => rfl).trans (HCirc.countP_on _ _ fun g => by cases g <;> rfl)

theorem kinds_expand : T.expand.gates.kinds = T.gates.kinds := funext fun k =>
  (HCirc.countP_expand fun _ => rfl).trans (congrFun (HCirc.kinds_on ..) k)

theorem OnFixed.expand (h : T.OnFixed) : T.expand.OnFixed :=
  (HCirc.countP_expand fun _ => rfl).trans ((HCirc.strays_on ..).trans h)

theorem calls_expand : T.expand.calls = T.calls := HCirc.calls_expand.trans (HCirc.calls_on ..)

theorem cost_job_expand_le : T.expand.job.cost ≤ 2 * (a' + o' + T.w) + T.r + 2 * T.gates.cost := by
  have : T.expand.gates.cost ≤ T.gates.cost := HCirc.cost_expand_le.trans_eq (HCirc.cost_on ..)
  have := T.gates.anc_le
  rw [HJob.cost, job, HCirc.cost_on]
  change 2 * (a' + o' + (T.w + T.gates.anc)) + T.r + _ ≤ _
  omega

theorem cost_expand_le : T.expand.cost ≤ 3 * T.cost :=
  cost_le_job.trans (cost_job_expand_le.trans (by rw [cost]; omega))

theorem w_le_expand : T.w ≤ T.expand.w := by exact Nat.le_add_right ..

theorem emb_expand_pad [HMode] [Phase] (h : T.WF a o) (β : HBox a o) : (T.box h β).Emb (T.expand.box h.expand β)
    fun p => (Function.extend (Fin.castLE w_le_expand) p.1 fun _ => false, p.2 ∘ Fin.cast r_expand) := by
  exact WF.emb_pad h h.expand (Fin.castAdd_injective ..) β
    (h.wf.pulls_expand wider_injective nodup_added wider_notMem (by simp) β)

theorem emb_expand [HMode] [Phase] (h : T.WF a o) (β : HBox a o) : ∃ e, (T.box h β).Emb (T.expand.box h.expand β) e :=
  ⟨_, emb_expand_pad h β⟩

end HUnit

/-- The job with elementary gates. -/
@[expose] def HJob.expand (J : HJob) : HJob := J.unit.expand.job

namespace HJob

variable {J : HJob}

theorem WF.expand [HMode] [Phase] (h : J.WF a o) : J.expand.WF a o := h.unit.expand.job

theorem le_w_expand : J.w ≤ J.expand.w := (Nat.le_add_left ..).trans (Nat.le_add_right ..)

theorem cost_expand_le : J.expand.cost ≤ 2 * J.cost := HUnit.cost_job_expand_le.trans (by simp [cost, unit]; omega)

theorem law_expand [HMode] [Phase] (h : J.WF a o) (β : HBox a o) : (J.expand.law β).map (·.take J.w) = J.law β :=
  have ⟨_, emb⟩ := HUnit.emb_expand h.unit β
  law_of_emb h h.unit.expand emb

end HJob

variable {Γ : Ctx} {a' o' : Γ.ι → ℕ} {T : ∀ i, HUnit (a' i) (o' i)}

private theorem polyU_anc (h : Poly Γ T) (mass : PBd Γ fun i => (T i).gates.mass) : PolyU Γ fun i => (T i).gates.anc :=
  (Poly.hcirc_erase h.hunit_gates mass).hcirc_anc.congr fun _ => congrArg _ (HCirc.anc_on ..)

theorem Poly.hunit_expand_w (h : Poly Γ T) (mass : PBd Γ fun i => (T i).gates.mass := h.hunit_mass) :
    PolyU Γ fun i => (T i).expand.w :=
  h.once fun h => (HUnit.polyU_w h).un_add (polyU_anc h mass.weaken)

theorem Poly.hunit_expand_r (h : Poly Γ T) : PolyU Γ fun i => (T i).expand.r := (HUnit.polyU_r h :)

theorem Poly.hunit_expand_mass (h : Poly Γ T) (mass : PBd Γ fun i => (T i).gates.mass := h.hunit_mass) :
    PBd Γ fun i => (T i).expand.gates.mass :=
  mass_expand ((polyU_anc h mass).congr (by simp)) (h.hunit_gates.hcirc_on
    (var.sum_map var (var.sum_map var var.fin_castAdd)) var) (mass.of_le fun _ => (HCirc.mass_on ..).le)

private theorem Poly.expand_held (h : Poly Γ T) (mass : PBd Γ fun i => (T i).gates.mass := h.hunit_mass) :
    Poly Γ fun i => (T i).expand := by
  have hn := polyU_anc h mass
  refine once hn ?_
  keep hn : PolyU Γ fun i => (T i).gates.anc
  have hw : PolyU Γ fun i => (T i).w := HUnit.polyU_w h
  have hC : Poly Γ fun i =>
      (T i).gates.on
        (Sum.map (fun k => UnaryNumber.mk k) (Sum.map (fun k => UnaryNumber.mk k) fun k => UnaryNumber.mk k))
    fun k => UnaryNumber.mk k := by poly
  have spare : Small Γ (fun _ => UnaryNumber ⊕ UnaryNumber ⊕ UnaryNumber) fun i w =>
      w ∈ (List.range (T i).gates.anc).map fun k => .inr (.inr (UnaryNumber.mk ((T i).w + k))) := by
    refine .of_le ((hw.bd.add hn.bd).add (.const 5)) fun i => List.forall_mem_map.2 fun k hk => ?_
    have := List.mem_range.1 hk
    simp [QL.leafCount]
    omega
  have gates := hcirc_expand (map_range (f := fun i k => .inr (.inr (UnaryNumber.mk ((T i).w + k)))) hn
    (hw.weaken.un_add var).inr.inr) hC spare
  refine (h.hunit_a.mk (h.hunit_o.mk ((hw.un_add hn).mk ((HUnit.polyU_r h).mk gates)))).of_enc fun i => ?_
  refine congrArg (fun C => QL.enc (UnaryNumber.mk _, UnaryNumber.mk _, UnaryNumber.mk _, UnaryNumber.mk _, C))
    (Eq.symm (HCirc.expand_on ..|>.trans ?_))
  refine congrArg₂ HCirc.expand ?_ ((HCirc.on_on ..).trans (congrArg ((T i).gates.on · _) (funext ?_)))
  · rw [← List.map_coe_finRange_eq_range, List.map_map]
    exact List.map_map
  · rintro (_ | _ | _) <;> rfl

theorem Poly.hunit_expand (h : Poly Γ T) (mass : PBd Γ fun i => (T i).gates.mass := h.hunit_mass) :
    Poly Γ fun i => (T i).expand := h.once fun h => h.expand_held mass.weaken

/-- The elementary gates, the wires in binary throughout. -/
theorem Poly.hunit_expand_gates (h : Poly Γ T) (gates : Poly Γ fun i => (T i).gates)
    (width : PolyU Γ fun i => (T i).expand.w) : Poly Γ fun i => (T i).expand.gates := by
  have digits := width.bd.lg
  have hn : PolyU Γ fun i => (T i).gates.anc :=
    (width.un_sub (HUnit.polyU_w h)).congr fun _ => congrArg UnaryNumber.mk (Nat.add_sub_cancel_left ..)
  have spare : Small Γ (fun i => Fin (a' i) ⊕ Fin (o' i) ⊕ Fin ((T i).w + (T i).gates.anc)) fun i w =>
      w ∈ (List.finRange (T i).gates.anc).map fun k => .inr (.inr (k.natAdd _)) := by
    refine .of_le (((PBd.const 2).mul digits).add (.const 5)) fun i => List.forall_mem_map.2 fun k _ => ?_
    have short := (leafCount_nat_le (k.natAdd (T i).w).1).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.size_le_size (k.natAdd (T i).w).2.le)) 1)
    exact (Nat.add_le_add_left (Nat.add_le_add_left short 2) 2).trans_eq (by simp [HUnit.expand]; omega)
  have hw := (HUnit.polyU_w h).toPoly
  exact hcirc_expand (((list_finRange hn).list_map (fin_natAdd hw.weaken var).inr.inr).resize_small
    (spare.list hn.bd) fun _ => ⟨by simp, fun _ => id⟩)
    (gates.hcirc_on (var.sum_map var (var.sum_map var var.fin_castAdd)) var) spare

theorem Poly.hjob_expand {J : Γ.ι → HJob} (h : Poly Γ J) : Poly Γ fun i => (J i).expand :=
  h.hjob_unit.hunit_expand.hunit_job h.hjob_unit.hunit_expand_mass

attribute [irreducible] HUnit.expand

end QL
