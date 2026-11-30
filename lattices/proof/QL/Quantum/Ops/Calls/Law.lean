/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Calls.Poly
import QL.Comb.Fun
public import QL.Text.Alg.Cost.Total
import QL.Comb.List.Basic
public import QL.Quantum.Ops.Jobs
public import QL.Ket.Operator.Embeds

/-! # What is measured after a template

`C.law β u` is the distribution of the wires after a run on the bits `u` and fresh registers. It does not change when a
template is simulated by another one (`Pulls`), when wires and registers are added, or when gates follow that only read
the wires of interest. -/

public section

namespace QL

open Crypto Quantum Matrix Ket Function
open scoped ENNReal

variable {ι κ ρ σ : Type} {a o a' o' : ℕ}

theorem take_ofFn_castLE {n m : ℕ} (le : n ≤ m) {y : Fin n → Bool} {z : Fin m → Bool}
    (h : ∀ i, z (i.castLE le) = y i) : (List.ofFn z).take n = .ofFn y :=
  List.ext_getElem (by simp [le]) fun k _ hk => by simpa using (h ⟨k, by simpa using hk⟩ :)

theorem HBox.nsq_run (β : HBox a o) (x) : nsq (β.V x *ᵥ tensorOfTwo (ket fun _ => false) β.adv) = 1 := by
  simp [nsq_mulVec_of_isometry _ (β.unitary x), β.nsq_adv]

namespace HCirc

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ] [DecidableEq σ] {β : HBox a o} {β' : HBox a' o'}
  {C C' : HCirc ι ρ} {D : HCirc κ σ}

/-- The template permutes the contents of the wires by the involution `π`. -/
structure Flips (C : HCirc ι ρ) (π : (ι → Bool) → ι → Bool) : Prop where
  inv : π.Involutive
  act : ∀ {a o} (β : HBox a o) ψ p, C.act β ψ p = ψ (π p.1, p.2)

theorem flips_xor [Phase] {c f} {ins outs : List ι} (h : (Gate.xor c f ins outs).WF) :
    (small [.xor c f ins outs] : HCirc ι ρ).Flips (Gate.flip c f ins outs) :=
  ⟨Gate.flip_flip h, fun _ _ _ => rfl⟩

/-- One controlled NOT for each member of `l`; no target is a control. -/
theorem act_ccxs {J : Type} (β : HBox a o) {cs : J → List ι} {t : J → ι} {l : List J} (hl : (l.map t).Nodup)
    (ne : ∀ j ∈ l, ∀ k ∈ l, t k ∉ cs j) (ψ : HAmp ι ρ β.W) {y y' : ι → Bool} (h)
    (flip : ∀ j ∈ l, y' (t j) = (y (t j) ^^ (cs j).all y)) (keep : ∀ i, (∀ j ∈ l, t j ≠ i) → y' i = y i) :
    (of (l.map fun j => .ccx (cs j) (t j))).act β ψ (y, h) = ψ (y', h) := by
  induction l generalizing ψ y' with
  | nil => rw [funext fun i => keep i nofun]; simp [HCirc.act]
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
    have fresh k (hk : k ∈ l) : t k ≠ t j := fun e => hj (e ▸ List.mem_map_of_mem hk)
    have controls : (cs j).all (update y' (t j) (y (t j))) = (cs j).all y := List.all_congr_mem fun i hi => by
      rw [update_of_ne fun e : i = t j => ne j (.head _) j (.head _) (e ▸ hi), keep i fun k hk e =>
        ne j (.head _) k hk (e ▸ hi)]
    rw [List.map_cons, act_of_cons, ih hl (fun _ m _ m' => ne _ (.tail _ m) _ (.tail _ m')) _
      (y' := update y' (t j) (y (t j)))]
    · refine congrArg (fun z => ψ (z, h)) (funext fun i => ?_)
      by_cases e : i = t j <;> simp [e, controls, flip]
    · exact fun k hk => (update_of_ne (fresh k hk) ..).trans (flip k (.tail _ hk))
    · intro i hi
      by_cases e : i = t j
      · simp [e]
      · exact (update_of_ne e ..).trans (keep i (List.forall_mem_cons.2 ⟨Ne.symm e, hi⟩))

theorem flips_nots {l : List ι} (hl : l.Nodup) :
    (of (l.map (.ccx [])) : HCirc ι ρ).Flips fun y k => y k ^^ decide (k ∈ l) :=
  ⟨fun y => by simp, fun β ψ p => act_ccxs β (hl.map injective_id) (fun _ _ _ _ => List.not_mem_nil) ψ p.2
    (by simp +contextual) fun i hi => by simp [show i ∉ l from (hi i · rfl)]⟩

variable [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype σ]

/-- The matrix of a template. -/
@[expose]
noncomputable def mat (C : HCirc ι ρ) (β : HBox a o) : Matrix ((ι → Bool) × (ρ → β.W)) ((ι → Bool) × (ρ → β.W)) ℂ :=
  LinearMap.toMatrix' (C.act β)

theorem mat_mulVec (C : HCirc ι ρ) (β : HBox a o) (ψ : HAmp ι ρ β.W) : C.mat β *ᵥ ψ = C.act β ψ :=
  LinearMap.toMatrix'_mulVec ..

theorem mat_append : (C ++ C').mat β = C'.mat β * C.mat β :=
  ext_iff_mulVec.2 fun ψ => by simp only [← mulVec_mulVec, mat_mulVec, act_append]

theorem mat_flatMap {X : Type} (F : X → HCirc ι ρ) (l : List X) :
    mat (l.flatMap F) β = wordProd (fun x => (F x).mat β) l := by
  induction l with
  | nil => exact LinearMap.toMatrix'_id
  | cons x l ih => simp [mat_append, ih, wordProd]

theorem mat_on {e : ι → κ} {f : ρ → σ} (he : e.Injective) (hf : f.Injective) :
    (C.on e f).mat β = ((Lens.along he).prod (.along hf)).lift (C.mat β) := ext_iff_mulVec.2 fun ψ => funext fun y => by
  simp only [Lens.lift_mulVec, mat_mulVec]
  exact (congrArg _ (((Lens.along he).prod (.along hf)).put_get y).symm).trans (act_on_extend he hf ..)

theorem WF.isUnitary_mat [HMode] [Phase] (h : C.WF a o) (β : HBox a o) : IsUnitary (C.mat β) := by
  ext p q
  simpa only [← mat_mulVec, mulVec_single_one, braket_ket] using! h.braket_act (β := β) (ket p) (ket q)

theorem WF.mat_adj [HMode] [Phase] (h : C.WF a o) : C.adj.mat β = (C.mat β)ᴴ :=
  left_inv_eq_left_inv (ext_iff_mulVec.2 fun ψ => by simp only [← mulVec_mulVec, mat_mulVec, h.act_adj_act, one_mulVec])
    (h.isUnitary_mat β)

/-- The state after a run on the bits `u` and fresh registers. -/
@[expose] noncomputable def start (C : HCirc ι ρ) (β : HBox a o) (u : ι → Bool) : HAmp ι ρ β.W :=
  C.act β (tensorOfTwo (ket u) (tensorOfFamily fun _ => β.adv))

/-- The distribution of the wires after a run on the bits `u` and fresh registers. -/
@[expose] noncomputable def law (C : HCirc ι ρ) (β : HBox a o) (u : ι → Bool) : PMF (ι → Bool) :=
  (born (C.start β u)).map Prod.fst

theorem law_congr (h : C.unroll = C'.unroll) (β : HBox a o) : C.law β = C'.law β := by
  funext u; rw [law, law, start, start, act_congr β h]

theorem Flips.start {π} (h : C.Flips π) (β : HBox a o) (u) : (C ++ C').start β u = C'.start β (π u) := by
  rw [HCirc.start, act_append]
  refine congrArg _ (funext fun p => ?_)
  simp only [h.act, tensorOfTwo_apply, Pi.single_apply, h.inv.eq_iff]

theorem Flips.law_left {π} (h : C.Flips π) (β : HBox a o) (u) : (C ++ C').law β u = C'.law β (π u) := by
  rw [law, law, h.start]

variable [HMode] [Phase]

theorem WF.nsq_start (h : C.WF a o) (β : HBox a o) (u : ι → Bool) : nsq (C.start β u) = 1 := by
  simp [start, h.nsq_act, β.nsq_adv]

theorem WF.born_of_pulls (h : C.WF a o) (h' : D.WF a' o') {G} (inj : Injective G) (pull : Pulls (D.act β') G (C.act β))
    {u u'} (init : tensorOfTwo (ket u') (tensorOfFamily fun _ => β'.adv) ∘ G =
      tensorOfTwo (ket u) (tensorOfFamily fun _ => β.adv)) :
    born (D.act β' (tensorOfTwo (ket u') (tensorOfFamily fun _ => β'.adv))) = (born (C.start β u)).map G :=
  born_eq_map inj ((pull _).trans (congrArg _ init)) (h'.nsq_start ..) (h.nsq_start ..)

/-- A template without registers that acts as the circuit `G`. -/
theorem WF.law_of_circ {C : HCirc ι (Fin 0)} (h : C.WF a o) {G : Circ ι} (hG : G.WF)
    (e : ∀ ψ y v, C.act β ψ (y, v) = G.act (fun z => ψ (z, v)) y) (u) : C.law β u = born (gatesOp G *ᵥ ket u) := by
  have run : C.start β u ∘ (·, Fin.elim0) = gatesOp G *ᵥ ket u := funext fun y => by
    rw [hG.gatesOp_mulVec]
    exact (e ..).trans (congrArg (G.act · y) (funext fun z => mul_one _))
  rw [law, born_eq_map (fun _ _ => congrArg Prod.fst) run (h.nsq_start ..)
    (by rw [nsq_mulVec_of_isometry _ hG.isUnitary, nsq_ket]), PMF.map_comp]
  exact PMF.map_id _

/-- Further wires keep their bits, and further registers are not seen. -/
theorem WF.law_on (h : C.WF a o) {e : ι → κ} {f : ρ → σ} (he : e.Injective) (hf : f.Injective) (β : HBox a o)
    (u : κ → Bool) :
    (C.on e f).law β u = (C.law β (u ∘ e)).map (extend e · u) := by
  let rest (t : {k // k ∉ Set.range f} → β.W) : σ → β.W := extend Subtype.val t fun _ => β.zero
  let E (p : ((ι → Bool) × (ρ → β.W)) × ({k // k ∉ Set.range f} → β.W)) := (extend e p.1.1 u, extend f p.1.2 (rest p.2))
  have off (v t) (k : {k // k ∉ Set.range f}) : extend f v (rest t) k = t k :=
    (extend_apply' _ _ _ k.2).trans (Subtype.val_injective.extend_apply ..)
  have hE : E.Injective := fun p q e' => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e'
    refine Prod.ext (Prod.ext (extend_injective he _ e₁) (funext fun k => ?_)) (funext fun k => ?_)
    · simpa only [hf.extend_apply] using congrFun e₂ (f k)
    · simpa only [off] using congrFun e₂ k
  have init (t) : (tensorOfTwo (ket u) (tensorOfFamily fun _ => β.adv) ∘ fun p => E (p, t)) =
      tensorOfFamily (fun _ => β.adv) t • tensorOfTwo (ket (u ∘ e)) (tensorOfFamily fun _ => β.adv) := by
    funext p
    have wires : extend e p.1 u = u ↔ p.1 = u ∘ e :=
      ⟨fun h => by rw [← h, extend_comp he], fun h => h ▸ Function.extend_comp_self e u⟩
    have regs (_ : Fintype (Set.range f)) : ∏ k : Set.range f, β.adv (extend f p.2 (rest t) k) = ∏ k, β.adv (p.2 k) :=
      ((Equiv.ofInjective f hf).prod_comp _).symm.trans (by simp [hf.extend_apply])
    simp only [E, Function.comp_apply, tensorOfTwo_apply, tensorOfFamily_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, wires,
      ← Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range f), regs, off]
    ring
  have run : (C.on e f).start β u ∘ E = tensorOfTwo (C.start β (u ∘ e)) (tensorOfFamily fun _ => β.adv) := by
    funext p
    refine (congrFun (pulls_on he hf u (rest p.2) _) p.1).trans ?_
    rw [init, map_smul]
    exact mul_comm ..
  have fresh : nsq (tensorOfFamily fun _ : {k // k ∉ Set.range f} => β.adv) = 1 := by simp [β.nsq_adv]
  rw [law, born_eq_map hE run ((h.on he hf).nsq_start ..) (by rw [nsq_tensorOfTwo, h.nsq_start, fresh, mul_one]), law,
    ← born_tensorOfTwo_fst (h.nsq_start β _) fresh]
  simp only [PMF.map_comp]; rfl

theorem WF.map_law_on (h : C.WF a o) {e : ι → κ} {f : ρ → σ} (he : e.Injective) (hf : f.Injective) (β : HBox a o) (u)
    {X : Type} {r : (κ → Bool) → X} (r' : (ι → Bool) → X) (hr : ∀ y, r y = r' (y ∘ e)) :
    ((C.on e f).law β u).map r = (C.law β (u ∘ e)).map r' := by
  simp only [h.law_on he hf, PMF.map_comp, comp_def r, hr, extend_comp he]

theorem Flips.law_right {π} (h : C'.Flips π) (wf : C.WF a o) (β : HBox a o) (u) :
    (C ++ C').law β u = (C.law β u).map π := by
  have e : (C ++ C').start β u ∘ Prod.map π id = C.start β u := funext fun p => by
    simp only [HCirc.start, act_append, Function.comp_apply, h.act, Prod.map, h.inv _, id]
  have one := wf.nsq_start β u
  have : nsq ((C ++ C').start β u) = 1 := by
    rw [← one, ← e]; exact ((h.inv.toPerm.prodCongr (.refl _)).sum_comp _).symm
  rw [law, law, born_eq_map (h.inv.injective.prodMap injective_id) e this one, PMF.map_comp, PMF.map_comp]; rfl

end HCirc

/-! ## Deferred measurement -/

namespace HCirc

variable [DecidableEq ι] [DecidableEq ρ] {C : HCirc ι ρ} {r : ρ}

/-- A register that no gate names is a spectator. -/
theorem pulls_update (h : C.All (r ∉ ·.regs)) (β : HBox a o) (v : β.W) :
    Pulls (C.act β) (Prod.map id (update · r v)) (C.act β) := by
  refine pulls_of_gates fun g hg χ => funext fun ⟨y, s⟩ => ?_
  have ne : ∀ k ∈ g.regs, k ≠ r := fun k hk e => h.unroll g hg (e ▸ hk)
  change g.act β χ _ = _
  cases g with
  | gate => rfl
  | call b ins outs k => simp [HGate.act, ne k (.head _), update_comm (ne k (.head _))]
  | zero k t => simp [HGate.act, ne k (.head _)]
  | swap c k k' =>
    have fix : Equiv.swap k k' r = r :=
      Equiv.swap_apply_of_ne_of_ne (ne k (.head _)).symm (ne k' (.tail _ (.head _))).symm
    cases hc : y c <;> simp [HGate.act, hc, update_comp_equiv, fix]

variable [Fintype ι] [Fintype ρ]

theorem law_nil (β : HBox a o) (u) : (of ([] : List (HGate ι ρ))).law β u = .pure u :=
  (born_tensorOfTwo_fst (nsq_ket u) (by simp [β.nsq_adv])).trans (born_ket u)

/-- A register that no gate names keeps its copy of the advice. -/
private theorem start_update (h : C.All (r ∉ ·.regs)) (β : HBox a o) (u) :
    ∃ Φ : (ι → Bool) × ({k // k ≠ r} → β.W) → ℂ, ∀ y s, C.start β u (y, s) = Φ (y, fun k => s k) * β.adv (s r) := by
  let init (p : (ι → Bool) × (ρ → β.W)) : ℂ := ket u p.1 * ∏ k ∈ {r}ᶜ, β.adv (p.2 k)
  refine ⟨fun p => C.act β init (p.1, (Equiv.funSplitAt r β.W).symm (β.zero, p.2)), fun y s => ?_⟩
  have split : tensorOfTwo (ket u) (tensorOfFamily fun _ => β.adv) ∘ Prod.map id (update · r (s r)) =
      β.adv (s r) • init := by
    funext p
    have off : ∏ k ∈ {r}ᶜ, β.adv (update p.2 r (s r) k) = ∏ k ∈ {r}ᶜ, β.adv (p.2 k) :=
      Finset.prod_congr rfl fun k hk => by rw [update_of_ne (by simpa using hk)]
    simp [tensorOfTwo_apply, tensorOfFamily_apply, init, Fintype.prod_eq_mul_prod_compl r, off, mul_left_comm]
  have back : update ((Equiv.funSplitAt r β.W).symm (β.zero, fun k => s k)) r (s r) = s := by
    funext k; by_cases e : k = r <;> simp [e]
  have := congrFun (pulls_update h β (s r) (tensorOfTwo (ket u) (tensorOfFamily fun _ => β.adv)))
    (y, (Equiv.funSplitAt r β.W).symm (β.zero, fun k => s k))
  rw [split, map_smul] at this
  simpa [start, back, mul_comm] using this

variable [HMode] [Phase]

/-- The state without the register that no gate names. -/
private theorem WF.exists_rest (h : C.WF a o) (fresh : C.All (r ∉ ·.regs)) (β : HBox a o) (u) :
    ∃ Φ : (ι → Bool) × ({k // k ≠ r} → β.W) → ℂ, nsq Φ = 1 ∧ C.law β u = (born Φ).map Prod.fst ∧
      ∀ y s, C.start β u (y, s) = Φ (y, fun k => s k) * β.adv (s r) := by
  obtain ⟨Φ, hΦ⟩ := start_update fresh β u
  let E : ((ι → Bool) × ({k // k ≠ r} → β.W)) × β.W ≃ (ι → Bool) × (ρ → β.W) := (Equiv.prodAssoc ..).trans
    ((Equiv.refl _).prodCongr ((Equiv.prodComm ..).trans (Equiv.funSplitAt r β.W).symm))
  have ne (k : {k // k ≠ r}) : k.1 ≠ r := k.2
  have split : C.start β u ∘ E = tensorOfTwo Φ β.adv := funext fun ⟨⟨y, s⟩, v⟩ => by simp [E, hΦ, tensorOfTwo_apply, ne]
  have one : nsq (tensorOfTwo Φ β.adv) = 1 :=
    split ▸ (E.sum_comp fun p => ‖C.start β u p‖ ^ 2).trans (h.nsq_start β u)
  have unit : nsq Φ = 1 := by simpa [β.nsq_adv] using one
  refine ⟨Φ, unit, ?_, hΦ⟩
  same_draws [law, born_eq_map E.injective split (h.nsq_start ..) one, ← born_tensorOfTwo_fst unit β.nsq_adv]

/-- Deferred measurement: a call on a fresh register and on blank output wires is a run of the box on what the input
wires show. -/
theorem WF.law_append_call (h : C.WF a o) {ins outs : List ι} (wf : Gate.Ports a o ins outs)
    (fresh : C.All (r ∉ ·.regs)) (reads : C.Reads (· ∈ outs)) (β : HBox a o) {u : ι → Bool}
    (hu : ∀ i ∈ outs, u i = false) : (C ++ of [.call false ins outs r]).law β u =
      (C.law β u).bind fun y => (β.law (Gate.read a ins y)).map (Gate.put outs · y) := by
  have one := WF.nsq_start (all_append.2 ⟨h, all_of.2 (List.forall_mem_singleton.2
    (show (HGate.call false ins outs r).WF a o from ⟨nofun, wf⟩))⟩) β u
  obtain ⟨-, ho, -, hn, hd⟩ := wf
  obtain ⟨Φ, unit, first, hΦ⟩ := h.exists_rest fresh β u
  have blank : ∀ p, C.start β u p ≠ 0 → ∀ i ∈ outs, p.1 i = false :=
    reads.act_ne_zero h (R := fun y => ∀ i ∈ outs, y i = false) (fun _ _ e hy i hi => e i hi ▸ hy i hi) fun p hp => by
      obtain rfl : p.1 = u := by_contra fun e => hp (by simp [tensorOfTwo_apply, e])
      exact hu
  let G (p : (ι → Bool) × (ρ → β.W)) : ((ι → Bool) × ({k // k ≠ r} → β.W)) × (Fin o → Bool) × β.W :=
    ((Gate.put outs (fun _ : Fin o => false) p.1, fun k => p.2 k), Gate.read o outs p.1, p.2 r)
  have back p : Gate.put outs (G p).2.1 (G p).1.1 = p.1 := by simp only [G, Gate.put_put, Gate.put_read ho]
  have hG : G.Injective := fun p q e => Prod.ext (by rw [← back, e, back]) ((Equiv.funSplitAt r β.W).injective
    (Prod.ext (congrArg (·.2.2) e) (congrArg (·.1.2) e)))
  have before p (v : (Fin o → Bool) × β.W) : C.start β u (Gate.put outs v.1 p.1, update p.2 r v.2) =
      Φ (G p).1 * tensorOfTwo (ket fun _ => false) β.adv v := by
    by_cases e : v.1 = fun _ => false
    · have off (k : {k // k ≠ r}) : update p.2 r v.2 k = p.2 k := update_of_ne k.2 ..
      simp [hΦ, tensorOfTwo_apply, e, G, off]
    · rw [tensorOfTwo_apply, ket, Pi.single_eq_of_ne e, zero_mul, mul_zero]
      refine by_contra fun ne => e ((Gate.read_put (y := p.1) ho hn v.1).symm.trans (funext fun k => ?_))
      have lt : k < outs.length := ho ▸ k.2
      simpa [Gate.read, lt] using blank _ ne _ (List.getElem_mem lt)
  let run (p : (ι → Bool) × ({k // k ≠ r} → β.W)) :=
    β.V (Gate.read a ins p.1) *ᵥ tensorOfTwo (ket fun _ => false) β.adv
  have ran (p) : nsq (run p) = 1 := by simp only [run, β.nsq_run]
  have after : (fun p => Φ p.1 * run p.1 p.2) ∘ G = (C ++ of [.call false ins outs r]).start β u := funext fun p => by
    have call := HGate.act_call (β := β) false ins outs r (C.start β u) p
    rw [funext (before p)] at call
    rw [start, act_append, ← start, act_of_cons, show (of []).act β = LinearMap.id from rfl, LinearMap.id_apply, call]
    simp only [run, G, Function.comp_apply, Gate.read_put_of_disjoint hd, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  have joint := born_eq_map hG after (nsq_dep unit ran) one
  rw [law, ← show (fun p => Gate.put outs p.2.1 p.1.1) ∘ G = Prod.fst from funext back, ← PMF.map_comp, ← joint,
    born_dep unit ran, first, PMF.map_bind, PMF.bind_map]
  refine congrArg _ (funext fun p => ?_)
  simp only [HBox.law, PMF.map_comp, Function.comp_def, run]

theorem law_call {ins outs : List ι} (wf : Gate.Ports a o ins outs) (β : HBox a o) {u : ι → Bool}
    (hu : ∀ i ∈ outs, u i = false) :
    (of [.call false ins outs r]).law β u = (β.law (Gate.read a ins u)).map (Gate.put outs · u) := by
  have run := WF.law_append_call (C := of []) (r := r) (all_of.2 nofun) wf (all_of.2 nofun) (all_of.2 nofun) β hu
  rwa [law_nil, PMF.pure_bind, law_congr (C' := of [.call false ins outs r]) (by simp)] at run

end HCirc

/-! ## Jobs -/

variable {β : HBox a o}

namespace HJob

variable {J : HJob} {Y : Type}

theorem WF.mono {m m' : HMode} {ph ph' : Phase} (h : J.WF (mode := m) (ph := ph) a o) (le : m.Le m')
    (phase : ph.allow → ph'.allow := by exact id) : J.WF (mode := m') (ph := ph') a o :=
  HCirc.WF.mono h le phase

/-- A job sees the foreign gates of its mode only. -/
theorem WF.law_over [mode : HMode] [ph : Phase] (h : J.WF a' o') {E : HEnv} (hE : ∀ f, mode.ext f → E.V f = β.env.V f) :
    J.law (β.over E) = J.law β := by
  rw [law, state, HCirc.WF.act_over h hE]; rfl

theorem WF.nsq_state [HMode] [Phase] (h : J.WF a o) (β : HBox a o) : nsq (J.state β) = 1 := HCirc.WF.nsq_start h β _

theorem law_eq (J : HJob) (β : HBox a o) : J.law β = (J.gates.law β fun _ => false).map List.ofFn := by
  rw [HCirc.law, PMF.map_comp]; rfl

theorem length_of_law {l} (h : J.law β l ≠ 0) : l.length = J.w := by
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact List.length_ofFn

theorem wf_ofJob [HMode] [Phase] {J : Job} (h : Circ.WF J.gates) : (ofJob J).WF a o := HCirc.WF.small h

@[simp] theorem calls_ofJob (J : Job) : (ofJob J).calls = 0 := HCirc.calls_small _

theorem law_ofJob [Phase] {J : Job} (h : Circ.WF J.gates) (β : HBox a o) : (ofJob J).law β = J.law :=
  (law_eq ..).trans (congrArg _ ((wf_ofJob h).law_of_circ h (HCirc.act_small (Circ.WF.act_own h)) _))

theorem wf_once [HMode] [Phase] (o : ℕ) (x : List Bool) : (once o x).WF x.length o := by
  refine HCirc.all_of.2 (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun _ _ => ⟨zero_le_two, .nil, nofun⟩,
    List.forall_mem_singleton.2 ⟨nofun, (List.length_map _).trans List.length_finRange,
      (List.length_map _).trans List.length_finRange, (List.nodup_finRange _).map (Fin.natAdd_injective ..),
      (List.nodup_finRange _).map (Fin.castAdd_injective ..), fun j h h' => ?_⟩⟩)
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 h
  obtain ⟨k', -, e⟩ := List.mem_map.1 h'
  exact Fin.castAdd_ne_natAdd _ _ e

@[simp] theorem calls_once (o : ℕ) (x : List Bool) : (once o x).calls = 1 := by
  unfold calls HJob.once
  simp [HCirc.calls, HCirc.flags, HGate.flag]

theorem cost_once_le (o : ℕ) (x : List Bool) : (once o x).cost ≤ 4 * (x.length + o) + 2 := by
  have := List.length_filter_le (x.get ·) (List.finRange x.length)
  simp [cost, once, HCirc.cost, HGate.cost, Function.comp_def] at this ⊢
  omega

theorem law_once (β : HBox a o) (x : Fin a → Bool) :
    ((once o (.ofFn x)).law β).map (·.take o) = (β.law x).map List.ofFn := by
  obtain ⟨x, rfl, rfl⟩ : ∃ (l : List Bool) (h : l.length = a), x = fun k => l.get (k.cast h.symm) :=
    ⟨.ofFn x, List.length_ofFn, by simp⟩
  change ((once o (.ofFn x.get)).law β).map _ = (β.law x.get).map _
  rw [List.ofFn_get]
  let nots := ((List.finRange x.length).filter (x.get ·)).map (·.natAdd o)
  have nodup : nots.Nodup := ((List.nodup_finRange _).filter _).map (Fin.natAdd_injective ..)
  let ins := (List.finRange x.length).map (Fin.natAdd o)
  let outs := (List.finRange o).map (Fin.castAdd x.length)
  have call : Gate.Ports x.length o ins outs :=
    (HCirc.all_of.1 (wf_once o x) _ (List.mem_append_right _ (.head _))).2
  have split : (once o x).law β = ((HCirc.of (nots.map (.ccx [])) ++ HCirc.of [.call false ins outs (0 : Fin 1)]).law β
      fun _ => false).map List.ofFn :=
    (law_eq ..).trans (congrArg _ (congrFun (HCirc.law_congr (by simp [once, nots, ins, outs, Function.comp_def]) β) _))
  rw [split, (HCirc.flips_nots nodup).law_left,
    HCirc.law_call call β (by simp [nots, outs, (Fin.castAdd_ne_natAdd _ _).symm]),
    show Gate.read x.length _ _ = x.get from funext fun k => by simp [Gate.read, nots, ins]]
  simp only [PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun y => take_ofFn_castLE (Nat.le_add_right ..) fun k => ?_)
  obtain ⟨-, len, -, distinct, -⟩ := call
  simpa [Gate.read, outs] using! congrFun (Gate.read_put len distinct y) k

theorem wp_run (J : HJob) (out : List Bool → Y) (p τ) (f : Y → ℝ≥0∞) :
    (J.run out).wp ((holeLaws β).fn p) τ f = p J + ∑' y, (J.law β).map out y * f y :=
  Alg.wp_ask_map (S := holeSig) (O := fun J => J.law β) J out p τ f

theorem asks_run {out : List Bool → Y} {ans ok} (h : ok J) : (J.run out).Asks ans ok :=
  .bind (.ask h) fun _ _ => .pure

theorem total_run (J : HJob) (out : List Bool → Y) (p : HJob → ℕ) : (J.run out).total holeAns p ≤ p J := by
  change (p J : ℝ≥0∞) + ⨆ μ ∈ Laws.on holeAns J, ∑' l, μ l * 0 ≤ _
  simp

end HJob

theorem holeAns_of_laws (J l) (h : (holeLaws β).ans J l) : holeAns J l :=
  have ⟨_, e, h⟩ := h; HJob.length_of_law (e ▸ h)

private theorem small_holeAns {Γ : Ctx} {J : Γ.ι → HJob} (hJ : Poly Γ J) :
    Small Γ (fun _ => List Bool) fun i => holeAns (J i) :=
  .length_eq (PolyU.bd (n := fun i => (J i).w) (PolyT.hd hJ))

theorem Feas.hrun {Γ : Ctx} {pace : Pace} {Y : Γ.ι → Type} [∀ i, Enc (Y i)] {J : Γ.ι → HJob}
    {out : ∀ i, List Bool → Y i} (hJ : Poly Γ J)
    (ho : Poly (Γ.ext (fun _ => List Bool) fun i l => l.length = (J i).w) fun p => out p.1 p.2.1) :
    Feas Γ (fun _ => holeAns) fun i => (J i).run (out i) :=
  .bind (.ask hJ (small_holeAns hJ)) (.pure ho)

@[poly] theorem Feas.hole_circ {Γ : Ctx} {pace : Pace} {J : Γ.ι → Job} (hJ : Poly Γ J) :
    Feas Γ (fun _ => holeAns) fun i => Hole.circ (J i) :=
  .ask hJ.hjob_ofJob (small_holeAns hJ.hjob_ofJob)

/-- `n` random bits. -/
@[expose] def Hole.toss (n : ℕ) : Alg holeSig (Fin n → Bool) := (QL.toss n).subst Hole.circ

/-- The answer has `o` bits. -/
@[expose] def runsAns (o : ℕ) : AllowedAnswers runsSig := fun _ l => l.length = o

/-- The answers of the box. -/
@[expose] def runsLaws (β : HBox a o) : Laws runsSig := fun x => {(β.law fun k => x.getD k false).map List.ofFn}

theorem StandsFor.hole_once :
    StandsFor (S := runsSig) holeAns (holeLaws β) (Hole.once o) (runsAns o) (runsLaws β) (·.length = a) := by
  refine ⟨fun x l ⟨_, e, h⟩ => ?_, fun x _ ⟨l, h, e⟩ => ?_,
    fun x h f => (HJob.wp_run ..).trans_le (Laws.le_fn (p := 0) ?_)⟩
  · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (show l ∈ PMF.support _ from e ▸ h)
    exact List.length_ofFn
  · obtain rfl : _ = l.take o := e
    exact List.length_take_of_le (h ▸ Nat.le_add_right ..)
  · have e : x = .ofFn fun k : Fin a => x.getD k false := List.ext_getElem (by simp [h]) fun _ _ _ => by simp [*]
    exact (congrArg (fun x => ((HJob.once o x).law β).map (·.take o)) e).trans (HJob.law_once ..)

/-! ## A job whose input is loaded by NOT gates -/

/-- NOT gates on the wires `l` come first. -/
@[expose, reducible]
def HJob.load (J : HJob) (l : List (Fin J.w)) : HJob := ⟨J.w, J.r, .of (l.map (.ccx [])) ++ J.gates⟩

/-- A job with an input register. -/
structure HReader : Type where
  rest : HJob
  /-- `(k, i, i')`: the wire `i` is flipped if the bit number `k` of the input is set, and `i'` if it is not -/
  load : List (ℕ × Fin rest.w × Fin rest.w)

namespace HReader

variable (ρ : HReader) (p y : List Bool)

/-- The job for the input `y`. -/
@[expose] def job : HJob := ρ.rest.load (ρ.load.map fun x => bif y.getD x.1 false then x.2.1 else x.2.2)

/-- The bit number `k` is fixed or is taken from another place, as `f k` says. -/
@[expose, reducible] def via (f : ℕ → Bool ⊕ ℕ) : HReader := ⟨ρ.rest, ρ.load.map fun x =>
  (f x.1).elim (fun b => (0, bif b then x.2.1 else x.2.2, bif b then x.2.1 else x.2.2)) (·, x.2)⟩

theorem job_via {f : ℕ → Bool ⊕ ℕ} {y y' : List Bool} (h : ∀ k, y'.getD k false = (f k).elim id (y.getD · false)) :
    (ρ.via f).job y = ρ.job y' := by
  refine congrArg ρ.rest.load ((List.map_map ..).trans (List.map_congr_left fun x _ => ?_))
  rw [h]
  dsimp only [Function.comp_apply]
  cases f x.1
  exacts [Bool.cond_self .., rfl]

/-- The input begins with `p`. -/
@[expose] def after : HReader := ρ.via fun k => if k < p.length then .inl (p.getD k false) else .inr (k - p.length)

theorem job_after : (ρ.after p).job y = ρ.job (p ++ y) := by
  unfold after
  refine ρ.job_via fun k => ?_
  split
  exacts [List.getD_append _ _ _ _ ‹_›, List.getD_append_right _ _ _ _ (Nat.le_of_not_lt ‹_›)]

/-- The input is `p`; nothing else is read. -/
@[expose] def fixed : HReader := ρ.via fun k => .inl (p.getD k false)

theorem job_fixed : (ρ.fixed p).job y = ρ.job p := by
  unfold fixed
  exact ρ.job_via fun _ => rfl

end HReader

/-- The wires to be flipped in order to write `s` on the first `n` wires and its complement on the others. -/
@[expose] def Hole.rails {n : ℕ} (s : Fin n → Bool) : List (Fin (n + n)) :=
  (List.finRange n).map fun k => bif s k then k.castAdd n else k.natAdd n

namespace Hole

variable {n : ℕ} {s : Fin n → Bool}

@[simp] theorem length_rails : (rails s).length = n := by simp [rails]

theorem nodup_rails : (rails s).Nodup := (List.nodup_finRange n).map fun k k' same => by
  cases h : s k <;> cases h' : s k' <;> simp only [h, h', Bool.cond_true, Bool.cond_false, Fin.ext_iff, Fin.val_castAdd,
    Fin.val_natAdd] at same ⊢ <;> omega

theorem castAdd_mem_rails {k : Fin n} : k.castAdd n ∈ rails s ↔ s k := by
  simp only [rails, List.mem_map, List.mem_finRange, true_and]
  refine ⟨fun ⟨k', same⟩ => ?_, fun set => ⟨k, by simp [set]⟩⟩
  cases h : s k' <;> simp only [h, Bool.cond_true, Bool.cond_false, Fin.ext_iff, Fin.val_castAdd,
    Fin.val_natAdd] at same
  · omega
  · exact Fin.ext same ▸ h

end Hole

theorem Poly.hole_rails {Γ : Ctx} {n : Γ.ι → ℕ} {s : ∀ i, Fin (n i) → Bool} (hn : PolyU Γ n) (hs : Poly Γ s) :
    Poly Γ fun i => Hole.rails (s i) := by
  poly [Hole.rails]

namespace HJob

variable {J : HJob} {l : List (Fin J.w)}

theorem cost_load : (J.load l).cost = J.cost + l.length := by
  simp [cost, HCirc.cost, HGate.cost, Function.comp_def]
  omega

theorem calls_load : (J.load l).calls = J.calls := by
  simp [calls, HCirc.calls, HCirc.flags, HGate.flag, Function.comp_def]

theorem WF.load [HMode] [Phase] (h : J.WF a o) : (J.load l).WF a o := HCirc.all_append.2 ⟨HCirc.wf_nots l, h⟩

end HJob

theorem Poly.hjob_load {Γ : Ctx} {J : Γ.ι → HJob} {l : ∀ i, List (Fin (J i).w)} (hJ : Poly Γ J) (hl : Poly Γ l) :
    Poly Γ fun i => (J i).load (l i) :=
  hJ.once fun hJ => hjob_mk (HJob.polyU_w hJ) (HJob.polyU_r hJ)
    ((hcirc_of (hl.weaken.list_map (HGate.poly_ccx nil var))).list_append hJ.hjob_gates)

/-! ## Units -/

namespace HUnit

variable {T : HUnit a' o'}

theorem WF.mono {m m' : HMode} {ph ph' : Phase} (h : T.WF (mode := m) (ph := ph) a o) (le : m.Le m')
    (phase : ph.allow → ph'.allow := by exact id) : T.WF (mode := m') (ph := ph') a o :=
  .mk (mode := m') (ph := ph') ((WF.wf (mode := m) (ph := ph) h).mono le phase) (WF.reads (mode := m) (ph := ph) h)

theorem at'_injective {W : Type} (x) : (T.at' (W := W) x).Injective := fun _ _ e =>
  Prod.ext (funext fun i => congrFun (congrArg Prod.fst e) (.inr (.inl i)))
    (Prod.ext (funext fun i => congrFun (congrArg Prod.fst e) (.inr (.inr i))) (congrArg Prod.snd e :))

private theorem mem_range_at' {W : Type} {x} {p : (Fin a' ⊕ Fin o' ⊕ Fin T.w → Bool) × (Fin T.r → W)}
    (h : ∀ i, p.1 (.inl i) = x i) : p ∈ Set.range (T.at' x) :=
  ⟨(fun i => p.1 (.inr (.inl i)), fun i => p.1 (.inr (.inr i)), p.2),
    Prod.ext (funext (by rintro (i | i | i); exacts [(h i).symm, rfl, rfl])) rfl⟩

/-- The unit keeps its input. -/
private theorem WF.input_eq [HMode] [Phase] (h : T.WF a o) {s p : _ × _} (ne : T.gates.act β (ket s) p ≠ 0)
    (i) : p.1 (.inl i) = s.1 (.inl i) :=
  h.reads.act_eq_zero h.wf (fun q hq i _ => by rw [by_contra fun e => hq (Pi.single_eq_of_ne e _)]) p ne _ rfl

theorem WF.isUnitary [HMode] [Phase] (h : T.WF a o) (β : HBox a o) (x) : IsUnitary (T.mat β x) := by
  ext q q'
  have inj := at'_injective (T := T) (W := β.W) x
  have key := (h.wf.braket_act (β := β) (ket (T.at' x q)) (ket (T.at' x q'))).trans (braket_ket ..)
  rw [one_apply, ← if_congr inj.eq_iff rfl rfl, ← key, mul_apply]
  exact Finset.sum_of_injOn _ inj.injOn (by simp) (fun p _ hp => mul_eq_zero_of_right _
    (by_contra fun ne => hp (by simpa using mem_range_at' (x := x) (h.input_eq ne)))) fun _ _ => rfl

/-- The unit is a box; its advice consists of one copy of the advice for each register. -/
@[expose]
noncomputable def box [mode : HMode] [ph : Phase] (T : HUnit a' o') (h : T.WF a o) (β : HBox a o) : HBox a' o' where
  W := (Fin T.w → Bool) × (Fin T.r → β.W)
  zero := (fun _ => false, fun _ => β.zero)
  V := T.mat β
  unitary := h.isUnitary β
  adv := tensorOfTwo (ket fun _ => false) (tensorOfFamily fun _ => β.adv)
  nsq_adv := by simp [β.nsq_adv]
  env := β.env

/-- A unit sees the foreign gates of its mode only. -/
theorem box_over [mode : HMode] [ph : Phase] (h : T.WF a o) {E : HEnv} (hE : ∀ f, mode.ext f → E.V f = β.env.V f) :
    T.box h (β.over E) = (T.box h β).over E := by
  have : T.mat (β.over E) = T.mat β := funext fun x => by simp only [mat, h.wf.act_over hE]
  unfold box HBox.over
  congr 1
  exact funext fun x => Subtype.ext (congrFun this x)

theorem plain_box [HMode] [Phase] (h : T.WF a o) (hβ : β.Plain) : (T.box h β).Plain := by
  change tensorOfTwo _ (tensorOfFamily fun _ => β.adv) = _
  rw [hβ, tensorOfFamily_single fun _ => β.zero, tensorOfTwo_single]; rfl

/-- On the states with the inputs `x` the unit applies its matrix. -/
theorem WF.act_at [HMode] [Phase] (h : T.WF a o) (β : HBox a o) (x) (χ : HAmp _ _ β.W) :
    T.gates.act β χ ∘ T.at' x = T.mat β x *ᵥ (χ ∘ T.at' x) := by
  funext p
  conv_lhs => rw [pi_eq_sum_univ' χ]
  simp only [map_sum, map_smul, Function.comp_apply, Finset.sum_apply, Pi.smul_apply, mulVec, dotProduct]
  refine (Fintype.sum_of_injective _ (at'_injective x) _ _ (fun s hs => ?_) fun q => ?_).symm
  · exact smul_eq_zero_of_right _ (by_contra fun ne => hs (mem_range_at' fun i => (h.input_eq ne i).symm))
  · exact (mul_comm ..).trans (congrArg (_ * T.gates.act β · _) (by congr))

theorem WF.adj_act_at [HMode] [Phase] (h : T.WF a o) (β : HBox a o) (x) (χ : HAmp _ _ β.W) :
    T.gates.adj.act β χ ∘ T.at' x = (T.mat β x)ᴴ *ᵥ (χ ∘ T.at' x) := by
  conv_rhs => rw [← h.wf.act_act_adj χ, h.act_at, mulVec_mulVec, h.isUnitary β x, one_mulVec]

/-- The output of a unit is read off the wires of its template. -/
theorem law_box [HMode] [Phase] (h : T.WF a o) (β : HBox a o) (x) :
    (T.box h β).law x = (T.gates.law β (Sum.elim x fun _ => false)).map fun y k => y (.inr (.inl k)) := by
  have init : tensorOfTwo (ket (Sum.elim x fun _ => false)) (tensorOfFamily fun _ => β.adv) ∘ T.at' x =
      tensorOfTwo (ket fun _ => false) (T.box h β).adv := funext fun p => by
    change _ = tensorOfTwo _ (tensorOfTwo (ket fun _ => false) (tensorOfFamily fun _ => β.adv)) p
    simp only [Function.comp_apply, tensorOfTwo_apply, at', Pi.single_apply, funext_iff, Sum.forall, Sum.elim_inl,
      Sum.elim_inr, implies_true, true_and, ite_and]
    split_ifs <;> simp
  have run : T.gates.start β _ ∘ T.at' x = _ := (h.act_at β x _).trans (congrArg _ init)
  same_draws [HCirc.law, born_eq_map (at'_injective x) run (h.wf.nsq_start ..) ((T.box h β).nsq_run x)]

theorem WF.job [HMode] [Phase] (h : T.WF a o) : T.job.WF a o := h.wf.on (Equiv.injective _) injective_id

@[simp] theorem calls_job : T.job.calls = T.calls := HCirc.calls_on ..

theorem cost_le_job : T.cost ≤ T.job.cost := by simp [cost, HJob.cost, job]; omega

/-- A unit without inputs is run as a job. -/
theorem law_job [HMode] [Phase] {T : HUnit 0 o'} (h : T.WF a o) (β : HBox a o) (x) :
    (T.job.law β).map (·.take o') = ((T.box h β).law x).map List.ofFn := by
  have blank : (Sum.elim x fun _ => false) = (fun _ => false) ∘ Hole.wires 0 o' T.w :=
    funext fun | .inl k => k.elim0 | .inr _ => rfl
  rw [HJob.law_eq, job, h.wf.law_on (Equiv.injective _) injective_id, law_box, blank]
  simp only [PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun y => take_ofFn_castLE (by omega) fun k => ?_)
  simpa [Hole.wires] using! (Hole.wires 0 o' T.w).injective.extend_apply y (fun _ => false) (.inr (.inl k))

end HUnit

namespace HJob

variable {J : HJob}

private theorem out_injective {w : ℕ} : Injective fun i : Fin w => (.inr (.inl i) : Fin 0 ⊕ Fin w ⊕ Fin 0) :=
  Sum.inr_injective.comp Sum.inl_injective

theorem WF.unit [HMode] [Phase] (h : J.WF a o) : J.unit.WF a o :=
  ⟨h.on out_injective injective_id, fun _ _ _ _ i _ => by rcases i with i | i; exacts [i.elim0, nofun]⟩

@[simp] theorem calls_unit : J.unit.calls = J.calls := HCirc.calls_on ..

theorem law_unit [HMode] [Phase] (h : J.WF a o) (β : HBox a o) (x) :
    ((J.unit.box h.unit β).law x).map List.ofFn = J.law β := by
  rw [HUnit.law_box, law_eq, unit, HCirc.WF.law_on h out_injective injective_id]
  simp only [PMF.map_comp, comp_def, out_injective.extend_apply]; rfl

end HJob

/-! ## One box inside another -/

/-- `β'` does on the image of `e` what `β` does. -/
structure HBox.Emb (β β' : HBox a o) (e : β.W → β'.W) : Prop where
  inj : e.Injective
  zero : e β.zero = β'.zero
  V : ∀ x, Embeds (Prod.map id e) (β'.V x) (β.V x)
  adv : β'.adv = funMatrix e *ᵥ β.adv
  env : β'.env = β.env
  alt : ∀ x, Embeds (Prod.map id e) (β'.alt x).1 (β.alt x).1

theorem HBox.Emb.named {β β' : HBox a o} {e} (h : β.Emb β' e) (k) : (β.named k).Emb (β'.named k) e :=
  ⟨h.inj, h.zero, by cases k; exacts [h.V, h.alt], h.adv, h.env, h.alt⟩

theorem HBox.Emb.plain {β β' : HBox a o} {e} (h : β.Emb β' e) (plain : β.Plain) : β'.Plain :=
  h.adv.trans (by rw [plain, Crypto.funMatrix_mulVec_single, h.zero])

theorem HBox.Emb.trans {β β' β'' : HBox a o} {e e'} (h : β.Emb β' e) (h' : β'.Emb β'' e') : β.Emb β'' (e' ∘ e) :=
  ⟨h'.inj.comp h.inj, (congrArg e' h.zero).trans h'.zero, fun x => ((h'.V x).comp (h.V x) :), by
    rw [h'.adv, h.adv, mulVec_mulVec, funMatrix_mul]; rfl, h'.env.trans h.env, fun x => ((h'.alt x).comp (h.alt x) :)⟩

private theorem HBox.Emb.dir {β β' : HBox a o} {e} (h : β.Emb β' e) (b x φ) :
    (β'.dir b x *ᵥ φ) ∘ Prod.map id e = β.dir b x *ᵥ (φ ∘ Prod.map id e) := by
  cases b
  exacts [((h.V x).inv (β'.unitary x) (β.unitary x)).pull φ, Intertwines.pull (by simpa [HBox.dir] using h.V x) φ]

private theorem HBox.Emb.adv_apply {β β' : HBox a o} {e} (h : β.Emb β' e) (w) : β'.adv (e w) = β.adv w := by
  rw [h.adv, funMatrix_mulVec_apply h.inj]

theorem HBox.Emb.act {β β' : HBox a o} {e} (h : β.Emb β' e) [DecidableEq ι] [DecidableEq ρ] (C : HCirc ι ρ) :
    Pulls (C.act β') (Prod.map id (e ∘ ·)) (C.act β) := by
  refine HCirc.pulls_of_gates fun g _ χ => funext fun ⟨y, v⟩ => ?_
  change g.act β' χ _ = _
  cases g with
  | gate => rw [HGate.act_gate, HGate.act_gate, h.env]; rfl
  | call b ins outs r k =>
    simpa [HGate.act, mulVec, dotProduct, comp_update] using congrFun ((h.named k).dir b (Gate.read a ins y)
      fun u => χ (Gate.put outs u.1 y, update (e ∘ v) r u.2)) (Gate.read o outs y, v r)
  | zero r t => simp [HGate.act, ← h.zero, h.inj.eq_iff]
  | swap c => cases hc : y c <;> simp [HGate.act, hc, comp_assoc]

/-- A unit does on the image of `e` what another one does, if the templates do. -/
theorem HUnit.WF.emb [HMode] [Phase] {a₁ o₁ a₂ o₂} {S S' : HUnit a' o'} (h : S.WF a₁ o₁) (h' : S'.WF a₂ o₂)
    {β : HBox a₁ o₁}
    {β' : HBox a₂ o₂} {e : (Fin S.w → Bool) × (Fin S.r → β.W) → (Fin S'.w → Bool) × (Fin S'.r → β'.W)}
    (he : Injective e) {G} (hG : ∀ x q, S'.at' x (Prod.map id e q) = G (S.at' x q))
    (pull : Pulls (S'.gates.act β') G (S.gates.act β))
    (zero : e (fun _ => false, fun _ => β.zero) = (fun _ => false, fun _ => β'.zero))
    (adv : tensorOfTwo (ket fun _ => false) (tensorOfFamily fun _ => β'.adv) ∘ e =
      tensorOfTwo (ket fun _ => false) (tensorOfFamily fun _ => β.adv)) (env : β'.env = β.env := by rfl) :
      (S.box h β).Emb (S'.box h' β') e := by
  suffices V : ∀ x, Embeds (Prod.map id e) (S'.mat β' x) (S.mat β x) from
    ⟨he, zero, V, (eq_funMatrix_of_nsq he ((congrArg nsq adv).trans ((S.box h β).nsq_adv.trans
      (S'.box h' β').nsq_adv.symm))).trans (congrArg (_ *ᵥ ·) adv), env, V⟩
  refine fun x => .of_pull (injective_id.prodMap he) (injective_id.prodMap he) (h'.isUnitary β' x) (h.isUnitary β x)
    fun φ => ?_
  obtain ⟨χ, rfl⟩ : ∃ χ : HAmp _ _ β'.W, χ ∘ S'.at' x = φ := ⟨_, extend_comp (HUnit.at'_injective x) φ 0⟩
  have e₁ (χ : HAmp _ _ β'.W) : (χ ∘ S'.at' x) ∘ Prod.map id e = (χ ∘ G) ∘ S.at' x :=
    funext fun q => congrArg χ (hG x q)
  exact (congrArg (· ∘ _) (h'.act_at β' x χ).symm).trans ((e₁ _).trans ((congrArg (· ∘ _) (pull χ)).trans
    ((h.act_at β x _).trans (congrArg (_ *ᵥ ·) (e₁ χ).symm))))

theorem HBox.Emb.law {β β' : HBox a o} {e} (h : β.Emb β' e) (x) : β'.law x = β.law x :=
  have run := (h.dir false x _).trans (congrArg (_ *ᵥ ·) (funext fun p => congrArg (_ * ·) (h.adv_apply p.2)))
  (congrArg _ (born_eq_map (injective_id.prodMap h.inj) run (β'.nsq_run x) (β.nsq_run x))).trans (PMF.map_comp ..)

theorem HBox.Emb.job_law [HMode] [Phase] {β β' : HBox a o} {e} (h : β.Emb β' e) {J : HJob} (wf : J.WF a o) :
    J.law β' = J.law β := by
  rw [HJob.law, HJob.state, HCirc.WF.born_of_pulls wf wf (injective_id.prodMap h.inj.comp_left) (h.act _)
    (u := fun _ => false) (funext fun p => by simp [tensorOfTwo_apply, tensorOfFamily_apply, h.adv_apply]),
      PMF.map_comp]; rfl

theorem HBox.Emb.unit [HMode] [Phase] {β β' : HBox a o} {e} (h : β.Emb β' e) {T : HUnit a' o'} (wf : T.WF a o) :
    (T.box wf β).Emb (T.box wf β') (Prod.map id (e ∘ ·)) :=
  wf.emb wf (injective_id.prodMap h.inj.comp_left) (fun _ _ => rfl) (h.act _)
    (Prod.ext rfl (funext fun _ => h.zero)) (funext fun p => by simp [tensorOfTwo_apply, tensorOfFamily_apply,
      h.adv_apply]) h.env

/-- Further wires that hold zero. -/
@[expose] noncomputable def HCirc.pad {W : Type} (e : ι → κ) (p : (ι → Bool) × W) : (κ → Bool) × W :=
  (extend e p.1 fun _ => false, p.2)

theorem HCirc.pulls_pad [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ] {C : HCirc ι ρ} {e : ι → κ} (he : e.Injective)
    (β : HBox a o) : Pulls ((C.on e id).act β) (pad e) (C.act β) := by
  have := pulls_on (C := C) he injective_id (fun _ => false) fun _ => β.zero
  simp only [extend_id] at this
  exact this

/-- Further wires that hold zero, beside the input and output wires. -/
theorem Hole.elim_extend {w w' : ℕ} {e : Fin w → Fin w'} (he : e.Injective) (x : Fin a → Bool) (y : Fin o → Bool)
    (u : Fin w → Bool) : Sum.elim x (Sum.elim y (extend e u fun _ => false)) =
      extend (Sum.map id (Sum.map id e)) (Sum.elim x (Sum.elim y u)) fun _ => false := by
  refine ((injective_id.sumMap (injective_id.sumMap he)).extend_eq ?_ ?_).symm
  · rintro (i | i | i)
    exacts [rfl, rfl, he.extend_apply u (fun _ => false) i]
  · rintro (i | i | i) hi
    exacts [(hi (.inl i) rfl).elim, (hi (.inr (.inl i)) rfl).elim,
      extend_apply' u (fun _ => false) i fun ⟨j, E⟩ => hi (.inr (.inr j)) (E ▸ rfl)]

/-- A unit with more wires, which start and end in the state zero. -/
theorem HUnit.WF.emb_pad [HMode] [Phase] {w w' r : ℕ} {C D} (h : (HUnit.mk w r C : HUnit a' o').WF a o)
    (h' : (HUnit.mk w' r D : HUnit a' o').WF a o) {e : Fin w → Fin w'} (he : e.Injective) (β : HBox a o)
    (pull : Pulls (D.act β) (HCirc.pad (Sum.map id (Sum.map id e))) (C.act β)) :
    (HUnit.box _ h β).Emb (HUnit.box _ h' β) (HCirc.pad e) := by
  have blank (u : Fin w → Bool) : extend e u (fun _ => false) = (fun _ => false) ↔ u = fun _ => false :=
    ⟨fun E => by rw [← extend_comp he u fun _ => false, E]; rfl, fun E => E ▸ extend_const ..⟩
  exact h.emb h' (fun p q E => Prod.ext (extend_injective he _ (congrArg Prod.fst E :)) (congrArg Prod.snd E :))
    (G := HCirc.pad _) (fun x q => Prod.ext (Hole.elim_extend he ..) rfl) pull (Prod.ext ((blank _).2 rfl) rfl)
    (funext fun p => by simp only [Function.comp_apply, tensorOfTwo_apply, HCirc.pad, Pi.single_apply, blank])

/-- A unit that contains the job is run in its place. -/
theorem HJob.law_of_emb [HMode] [Phase] {J : HJob} {S : HUnit 0 J.w} {β : HBox a o} {β' : HBox a' o'} (h : J.WF a o)
    (h' : S.WF a' o') {e} (emb : (J.unit.box h.unit β).Emb (S.box h' β') e) :
    (S.job.law β').map (·.take J.w) = J.law β := by
  rw [HUnit.law_job h' β' Fin.elim0, emb.law, law_unit h]

end QL
