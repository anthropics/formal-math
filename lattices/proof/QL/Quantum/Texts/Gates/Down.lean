/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Listing.Words.Close
import QL.Num.Real.Root
public import QL.Quantum.Texts.Calls.Noisy
public import QL.Quantum.Listing.Once.Basic

/-! # The T gates of a template are replaced by a word in other gates -/

public section

namespace QL

open Alg Function
open scoped ENNReal NNReal

/-! ## An algorithm whose jobs are compiled to another set of gates -/

section
variable {a o : ℕ} {α : Type}

/-- The number of gates, which is computed without unrolling the blocks. -/
@[expose] def HCirc.count {ι ρ : Type} (C : HCirc ι ρ) : ℕ := (C.map fun b => b.1 * b.2.length).sum

theorem HCirc.count_eq {ι ρ : Type} (C : HCirc ι ρ) : C.count = C.unroll.length := by
  simp [count, unroll, List.length_flatMap]

theorem Poly.hcirc_count {Γ : Ctx} {ι ρ : Γ.ι → Type} [∀ i, Enc (ι i)] [∀ i, Enc (ρ i)] {C : ∀ i, HCirc (ι i) (ρ i)}
    (h : Poly Γ C) : Poly Γ fun i => (C i).count := by
  poly [HCirc.count]

/-- An error of `2^-(L + log k)` for each of `k` items is an error of `2^-L` in all. -/
theorem mul_half_pow_add_size_le {j k : ℕ} (h : j ≤ k) (L : ℕ) : (j * 2⁻¹ ^ (L + k.size) : ℝ) ≤ 2⁻¹ ^ L :=
  mul_half_pow_le (mod_cast h.trans k.lt_size_self.le) (add_comm ..).le

/-- The job `D J` is run in the place of `J`. -/
@[expose] def Hole.compiled (D : HJob → HJob) (J : HJob) : Alg holeSig (List Bool) := (D J).run (·.take J.w)

theorem sure_compiled {D : HJob → HJob} (wide : ∀ J, J.w ≤ (D J).w) (J : HJob) :
    (Hole.compiled D J).Sure holeAns (holeAns J) := by
  rintro _ ⟨l, out, rfl⟩
  exact List.length_take_of_le ((wide J).trans_eq (Eq.symm out))

theorem Alg.Asks.once_compiled {t : Alg holeSig α} {D : HJob → HJob} (h : t.Asks holeAns HJob.Once)
    (wide : ∀ J, J.w ≤ (D J).w) (once : ∀ J, J.Once → (D J).Once) :
    (t.subst (Hole.compiled D)).Asks holeAns HJob.Once :=
  .subst (sure_compiled wide) h fun J hJ => HJob.asks_run (once J hJ)

/-- The compiled jobs have at most as many calls and polynomially many times as many steps. -/
theorem HFast.compiled {mode mode' : HMode} {ph ph' : Phase} {Γ : Ctx} {a o a' o' N c : Γ.ι → ℕ} {γ : Γ.ι → Type}
    [∀ i, Enc (γ i)] {t : ∀ i, Alg holeSig (γ i)} (h : HFast Γ (mode := mode) (ph := ph) a o N c t)
    {D : Γ.ι → HJob → HJob} {m : (Γ.all fun _ => HJob).ι → ℕ} (hD : Poly (Γ.all fun _ => HJob) fun p => D p.1 p.2.1)
    (hm : PBd (Γ.all fun _ => HJob) m) (wide : ∀ i J, J.w ≤ (D i J).w) (calls : ∀ i J, (D i J).calls ≤ J.calls)
    (cost : ∀ i J, (D i J).cost ≤ (J.cost + 1) * m ⟨i, J, trivial⟩)
    (wf : ∀ i J, J.WF (mode := mode) (ph := ph) (a i) (o i) → (D i J).WF (mode := mode') (ph := ph') (a' i) (o' i)) :
    HFast Γ (mode := mode') (ph := ph') a' o' (fun i => N i + 1) c fun i => (t i).subst (Hole.compiled (D i)) := by
  obtain ⟨k, hk, steps⟩ := letI := mode; letI := ph; h.cost_le
  obtain ⟨brisk, fits, total, -⟩ := h
  let Δ := Γ.query (fun _ => holeSig) fun i J => (t i).Asked holeAns J
  have hJ : Poly Δ fun p => (p.2.1 : HJob) := .var
  have any : Δ.Le (Γ.all fun _ => HJob) fun p => ⟨p.1, p.2.1, trivial⟩ := Ctx.Le.refl.ext.cut hJ fun _ => trivial
  refine subst (S := fun _ => holeSig) (p := fun _ J => J.calls) brisk
    (run (hD.le any) (.list_take_un (HJob.polyU_w hJ).weaken .var) (fun p => wf _ _ (fits _ _ p.2.2))
      ((hk.weaken.add (.const 1)).mul (hm.le any)) (fun p => (cost ..).trans ?_) fun _ => calls ..)
    (fun i J _ => sure_compiled (wide i) J) (fun _ _ => trivial) total
  rw [← mul_assoc]
  gcongr
  nlinarith [steps _ _ p.2.2, Nat.zero_le (N p.1), Nat.zero_le (k p.1)]

theorem HFast.exists_law [HMode] [Phase] {Γ : Ctx} {a o N c : Γ.ι → ℕ} {γ : Γ.ι → Type} [∀ i, Enc (γ i)]
    {t : ∀ i, Alg holeSig (γ i)} (h : HFast Γ a o N c t) (i) {a' o'} (β : HBox a' o') :
    ∃ μ, (t i).Below (holeLaws β) μ ∧ ∀ ν, (t i).Below (holeLaws β) ν → ν = μ :=
  have ⟨_, _, events⟩ := h.events
  have ⟨μ, law⟩ := (HBox.Noise.none β).exists_dist (events i)
  ⟨μ, law.below, fun _ below => below.eq fun g => (law g).le⟩

variable [mode : HMode] [ph : Phase] {a' o' : ℕ} {β : HBox a o} {β' : HBox a' o'} {D : HJob → HJob} {η : ℝ}
  {t : Alg holeSig α}

/-- With the box `β'`, the compiled jobs carry out the jobs with the box `β` up to `η`, and the bare ones exactly. -/
structure Hole.Compiles (D : HJob → HJob) (β' : HBox a' o') (β : HBox a o) (η : ℝ) : Prop where
  wide : ∀ J, J.w ≤ (D J).w
  near : ∀ J, J.WF a o → (((D J).law β').map (·.take J.w)).totalVariation (J.law β) ≤ η
  bare : ∀ J, J.WF a o → J.Bare → ((D J).law β').map (·.take J.w) = J.law β

namespace Hole.Compiles

/-- The compiled jobs as a way to carry out the jobs with an error. -/
@[expose] noncomputable def noise (h : Compiles D β' β η) : β.Noise :=
  ⟨η, fun J => ((D J).law β').map (List.take J.w),
    fun J _ => Hole.length_of_map_take (h.wide J) fun _ => HJob.length_of_law, h.near, h.bare⟩

theorem wp_compiled (h : Compiles D β' β η) (f : α → ℝ≥0∞) :
    (t.subst (Hole.compiled D)).wp ((holeLaws β').fn 0) 0 f = t.wp (h.noise.laws.fn 0) 0 f := by
  rw [wp_subst]
  congr 1
  funext J g
  exact ((Law.ask (S := holeSig) (q := D J) rfl).map _ g).trans
    (Law.ask (S := holeSig) (L := h.noise.laws) (q := J) rfl g).symm

/-- The errors of at most `E` jobs add up. -/
theorem distWithin (h : Compiles D β' β η) {E : ℕ} (events : t.events (.on holeAns) ≤ E) {s : ℝ≥0} (le : E * η ≤ s) {μ}
    (law : (t.subst (Hole.compiled D)).Dist (holeLaws β') μ) : t.DistWithin β s μ :=
  ⟨h.noise, HBox.Noise.within_of_events events le, fun g => (h.wp_compiled g).symm.trans (law g)⟩

end Hole.Compiles

variable {Γ : Ctx} {a o N c : Γ.ι → ℕ} {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {t : ∀ i, Alg holeSig (γ i)}

/-- A bound for the number of jobs is computed. -/
theorem HFast.exists_jobs_le (h : HFast Γ a o N c t) (hΓ : (QCtx.of Γ).Ok) :
    ∃ n : Γ.ι → ℕ, Poly Γ n ∧ ∀ i, (t i).events (.on holeAns) ≤ n i :=
  have ⟨_, hE, events⟩ := h.events
  have ⟨n, hn, le⟩ := hΓ.unary _ hE
  ⟨n, hn.toPoly, fun i => (events i).trans (Nat.cast_le.2 (le i))⟩

/-- The only law below an algorithm whose bounds hold in every run is its distribution. -/
theorem HFast.dist_of_below (h : HFast Γ a o N c t) {i} {β : HBox (a i) (o i)} {μ}
    (below : Below (t i) (holeLaws β) μ) :
    (t i).Dist (holeLaws β) μ :=
  have ⟨_, law⟩ := h.exists_dist i β
  below.eq (fun g => (law g).le) ▸ law

end

/-! ## The T gates -/

variable {ι ρ : Type} {a o s : ℕ} {W : Circ (Fin (s + 1))} {A : List ι}

namespace HGate

/-- Whether the gate is a T gate. -/
@[expose] def isPhase : HGate ι ρ → Bool
  | gate (.t _) => true
  | _ => false

/-- A T gate becomes the word `W` on its wire and the spare wires `A`. -/
@[expose] def _root_.QL.Gate.down (W : Circ (Fin (s + 1))) (A : List ι) : Gate ι → Circ ι
  | .t i => .place (i :: A) W
  | g => [g]

@[inherit_doc Gate.down]
abbrev down (W : Circ (Fin (s + 1))) (A : List ι) : HGate ι ρ → List (HGate ι ρ) := lift (Gate.down W A)

theorem down_cases (g : HGate ι ρ) : (∃ i, g = gate (.t i)) ∨ g.isPhase = false ∧ g.down W A = [g] := by
  rcases g with (_ | _ | _) | _ <;> simp [isPhase, lift, Gate.down]

end HGate

/-- A word for the T gate on its first wire is a word for the T gate wherever it is placed. -/
theorem Circ.near_place [HEnv] [Fintype ι] [DecidableEq ι] {al ph ε} (hW : W.WF (al := al) (ph := ph))
    (near : NearUpToPhase ε (gatesOp W) (Gate.t 0).op) {i : ι} (distinct : (i :: A).Nodup) (len : A.length = s) :
    NearUpToPhase ε (gatesOp (place (i :: A) W)) (Gate.t i).op := by
  subst len
  have inj := List.nodup_iff_injective_get.1 distinct
  rw [place_eq (l := i :: A), hW.gatesOp_on inj]
  exact (Gate.WF.op_map (g := .t 0) (al := al) (ph := .all) trivial inj).symm ▸ near.lift (.along inj)

namespace HCirc

/-- The number of T gates. -/
@[expose] def phases (C : HCirc ι ρ) : ℕ := C.unroll.countP HGate.isPhase

/-- Each T gate becomes the word `W` on its wire and the spare wires `A`. -/
@[expose]
def down (W : Circ (Fin (s + 1))) (A : List ι) (C : HCirc ι ρ) : HCirc ι ρ := C.replace (HGate.down W A)

/-- No T gate acts on a wire of `A`. -/
@[expose] def Spares (A : List ι) (C : HCirc ι ρ) : Prop := C.All fun g => ∀ i, g = .gate (.t i) → i ∉ A

variable {C : HCirc ι ρ}

theorem phases_on {κ σ : Type} (e : ι → κ) (f : ρ → σ) : (C.on e f).phases = C.phases :=
  countP_on e f fun g => by rcases g with (_ | _ | _) | _ <;> rfl

theorem spares_on {κ σ : Type} {A : List κ} {e : ι → κ} (h : ∀ i, e i ∉ A) (f : ρ → σ) : (C.on e f).Spares A :=
  All.on (P := fun _ => True) (fun _ _ _ _ => trivial) fun g _ i same => by
    rcases g with (_ | _ | _) | _ <;> cases same
    exact h _

theorem uses_down : (C.down W A).uses = C.uses := uses_lift

theorem calls_down : (C.down W A).calls = C.calls := calls_lift

theorem cost_down_le : (C.down W A).cost ≤ (W.cost + 1) * C.cost := cost_lift_le W.cost.succ_pos fun γ => by
  cases γ
  case t => exact (Circ.cost_place_le ..).trans (by simp [Gate.cost])
  all_goals simp [Gate.down, Circ.cost, add_mul]

variable [mode : HMode]

theorem WF.down {ph ph' : Phase} (h : C.WF (ph := ph) a o) (hW : W.WF (al := .both mode.ext) (ph := ph'))
    (hA : A.Nodup) (spare : C.Spares A) : (C.down W A).WF (ph := ph') a o :=
  h.lift spare .refl fun γ wf off => by
    cases γ
    case t => exact hW.place (List.nodup_cons.2 ⟨off _ rfl, hA⟩)
    all_goals exact List.forall_mem_singleton.2 wf

/-- The spare wires may be in any state. -/
theorem Close.down [DecidableEq ι] [DecidableEq ρ] [Fintype ι] [Fintype ρ] {β : HBox a o} {ε : ℝ}
    (near : NearUpToPhase ε (@gatesOp β.env _ _ _ W) ((Gate.t 0).op (ex := β.env))) (wf : C.WF a o)
    (hW : W.WF (al := .both mode.ext)) (hA : A.Nodup) (len : A.length = s) (spare : C.Spares A) :
    Close β (C.phases * ε) (C.down W A) C := by
  have total : (C.unroll.map fun g => if g.isPhase then ε else 0).sum = C.phases * ε := by
    simp [phases, List.sum_map_ite, List.countP_eq_length_filter]
  refine total ▸ Close.lift wf (fun g => by split; exacts [near.nonneg, le_rfl]) fun γ hγ => ?_
  cases γ
  case t i =>
    have distinct : (i :: A).Nodup := List.nodup_cons.2 ⟨All.unroll spare _ hγ i rfl, hA⟩
    exact ⟨hW.place distinct, letI := β.env; Circ.near_place hW near distinct len⟩
  all_goals exact ⟨List.forall_mem_singleton.2 (wf.unroll _ hγ),
    by simpa [Gate.down, gatesOp, wordProd] using .refl le_rfl⟩

end HCirc

namespace HJob

/-- The last `s` wires. -/
@[expose] def spare (w s : ℕ) : List (Fin (w + s)) := (List.finRange s).map (Fin.natAdd w)

/-- The job with the word `W` for each T gate, on `s` more wires. -/
@[expose] def down (W : Circ (Fin (s + 1))) (J : HJob) : HJob :=
  ⟨J.w + s, J.r, (J.gates.on (Fin.castAdd s) id).down W (spare J.w s)⟩

variable {J : HJob}

theorem nodup_spare {w : ℕ} : (spare w s).Nodup := (List.nodup_finRange s).map (Fin.natAdd_injective ..)

theorem spares : (J.gates.on (Fin.castAdd s) id).Spares (spare J.w s) :=
  HCirc.spares_on (fun i => by simp [spare, Fin.ext_iff]; omega) id

theorem calls_down : (J.down W).calls = J.calls := HCirc.calls_down.trans (HCirc.calls_on ..)

theorem Once.down (h : J.Once) : (J.down W).Once :=
  (congrArg List.Nodup HCirc.uses_down).mpr (HCirc.Once.on h _ injective_id)

theorem cost_down_le : (J.down W).cost ≤ (W.cost + 1) * J.cost + 2 * s := by
  have gates : (J.down W).gates.cost ≤ (W.cost + 1) * J.gates.cost :=
    HCirc.cost_down_le.trans_eq (congrArg _ (HCirc.cost_on ..))
  have wires : 2 * J.w + J.r ≤ (W.cost + 1) * (2 * J.w + J.r) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  rw [cost, cost, mul_add _ _ J.gates.cost]
  change 2 * (J.w + s) + J.r + _ ≤ _
  omega

variable [mode : HMode]

theorem WF.down {ph ph' : Phase} (h : J.WF (ph := ph) a o) (hW : W.WF (al := .both mode.ext) (ph := ph')) :
    (J.down W).WF (ph := ph') a o :=
  HCirc.WF.down (letI := ph; HCirc.WF.on h (Fin.castAdd_injective ..) injective_id) hW nodup_spare spares

theorem tv_law_down {β : HBox a o} {ε : ℝ}
    (near : NearUpToPhase ε (@gatesOp β.env _ _ _ W) ((Gate.t 0).op (ex := β.env))) (wf : J.WF a o)
    (hW : W.WF (al := .both mode.ext)) :
    (((J.down W).law β).map (·.take J.w)).totalVariation (J.law β) ≤ J.gates.phases * ε := by
  have padded := HCirc.WF.on wf (Fin.castAdd_injective J.w s) injective_id
  have close := HCirc.Close.down near padded hW nodup_spare (by simp [spare]) spares
  have idle : ((J.gates.on (Fin.castAdd s) id).law β fun _ => false).map (fun y => (List.ofFn y).take J.w) =
      (J.gates.law β fun _ => false).map List.ofFn := by
    refine HCirc.WF.map_law_on wf (Fin.castAdd_injective ..) injective_id β _ List.ofFn fun y => ?_
    simp [List.ofFn_add]
    rfl
  rw [law_eq, law_eq, PMF.map_comp, ← idle, ← HCirc.phases_on (Fin.castAdd s) id]
  exact (PMF.tv_map_le ..).trans (close.tv_law padded (wf.down hW) _)

end HJob

namespace Poly

variable {Γ : Ctx} {s : Γ.ι → ℕ} {W : ∀ i, Circ (Fin (s i + 1))}

theorem hcirc_down {ι ρ : Γ.ι → Type} [∀ i, Enc (ι i)] [∀ i, Enc (ρ i)] {A : ∀ i, List (ι i)}
    {C : ∀ i, HCirc (ι i) (ρ i)} (hs : Poly Γ s) (hW : Poly Γ W) (hA : Poly Γ A) (hC : Poly Γ C) :
    Poly Γ fun i => (C i).down (W i) (A i) := by
  refine hW.once ?_
  keep hW
  refine hA.once ?_
  keep hA
  have view {i} (g : Gate (ι i)) : g.view.elim (fun _ => [g]) (Sum.elim (fun j => Circ.place (j :: A i) (W i))
      fun _ => [g]) = g.down (W i) (A i) := by cases g <;> rfl
  exact hC.hcirc_replace (var.hgate_lift (.congr (by poly [circ_place]) fun p => view p.2.1))

theorem hjob_down {J : Γ.ι → HJob} (hs : PolyU Γ s) (hW : Poly Γ W) (hJ : Poly Γ J) :
    Poly Γ fun i => (J i).down (W i) := by
  refine hJ.once ?_
  keep hJ
  have hw := HJob.polyU_w hJ
  exact hjob_mk (hw.un_add hs) (HJob.polyU_r hJ) (hcirc_down hs.toPoly hW
    (list_map (PolyEnum.fin hs) (hw.toPoly.weaken.fin_natAdd var)) (hJ.hjob_gates.hcirc_on var.fin_castAdd var))

end Poly

/-! ### Words of any accuracy -/

/-- Among the foreign gates `E` the word `W` is within `ε` of a T gate on its first wire. -/
structure ForT [mode : HMode] [ph : Phase] (E : HEnv) (ε : ℝ) (W : Circ (Fin (s + 1))) : Prop where
  wf : W.WF (al := .both mode.ext)
  elem : ∀ g ∈ W, g.Elem
  close : NearUpToPhase ε (@gatesOp E _ _ _ W) ((Gate.t 0).op (ex := E))

/-- Words within `2⁻ᵗ` of a T gate are computed in time polynomial in `t`. -/
class TWords [mode : HMode] [ph : Phase] (E : HEnv) : Prop where
  exists_words : ∃ (s : ℕ) (W : ℕ → Circ (Fin (s + 1))),
    PolyU.Constant s ∧ (∀ {Γ : Ctx} {t : Γ.ι → ℕ}, PolyU Γ t → Poly Γ fun i => W (t i)) ∧
      ∀ t, ForT E (2⁻¹ ^ t) (W t)

theorem HJob.Bare.phases {J : HJob} (h : J.Bare) : J.gates.phases = 0 :=
  List.countP_eq_zero.2 fun g hg => by
    have bare := HCirc.All.unroll h g hg
    rcases g with (_ | _ | _) | _ <;> simp_all [HGate.Bare, HGate.isPhase]

theorem ForT.compiles {mode mode' : HMode} {ph : Phase} (le : mode.Le mode') {s : ℕ}
    {W : ℕ → Circ (Fin (s + 1))} {E : HEnv} (h : ∀ t, ForT (mode := mode') (ph := ph) E (2⁻¹ ^ t) (W t))
    {β : HBox a o} (env : ∀ f, mode.ext f → E.V f = β.env.V f) (L : ℕ) :
    Hole.Compiles (mode := mode) (ph := .all) (fun J => J.down (W (L + J.gates.count.size))) (β.over E) β
      (2⁻¹ ^ L) := by
  have near (J : HJob) (wf : J.WF (mode := mode) (ph := .all) a o) := wf.law_over (mode := mode) (ph := .all) env ▸
    HJob.tv_law_down (β := β.over E) (h (L + J.gates.count.size)).close (wf.mono le)
      (Circ.WF.mono (h _).wf fun _ => trivial)
  refine Hole.Compiles.mk (mode := mode) (ph := .all) (fun _ => Nat.le_add_right ..) (fun J wf => (near J wf).trans ?_)
    fun J wf bare => PMF.eq_of_tv_le_zero ((near J wf).trans_eq (by simp [bare.phases]))
  exact mul_half_pow_add_size_le (J.gates.count_eq ▸ List.countP_le_length) L

/-- Among the foreign gates `E` the algorithm `t'` carries out the jobs of `t` with errors of at most `2^-L` in all. -/
structure Alg.Lowers [mode : HMode] {α : Type} (t' t : Alg holeSig α) (E : HEnv) (a o L : ℕ) : Prop where
  once : t.Asks holeAns HJob.Once → t'.Asks holeAns HJob.Once
  regs : t'.total holeAns HJob.r ≤ t.total holeAns HJob.r
  sure : ∀ {P}, t.Sure holeAns P → t'.Sure holeAns P
  event : t.Event → t'.Event
  law : ∀ {a' o'} (β : HBox a' o'), a = a' → o = o' → (∀ f, mode.ext f → E.V f = β.env.V f) →
    ∀ μ, t'.Below (holeLaws (β.over E)) μ → t.DistWithin β (2⁻¹ ^ L) μ

variable {mode mode' : HMode} {ph : Phase} {E : HEnv} [words : TWords (mode := mode') (ph := ph) E] {Γ : Ctx}
  {a o N c L : Γ.ι → ℕ} {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {t : ∀ i, Alg holeSig (γ i)}

/-- The T gates in the jobs of an algorithm that runs at most `n i` jobs are replaced by the words `W d`. -/
theorem HFast.exists_words_le (le : mode.Le mode') (h : HFast Γ (mode := mode) (ph := .all) a o N c t)
    (hL : PolyU Γ L) {n : Γ.ι → ℕ} (hn : Poly Γ n) (jobs : ∀ i, (t i).events (.on holeAns) ≤ n i) :
    ∃ (s : ℕ) (W : ℕ → Circ (Fin (s + 1))),
      let t' i := (t i).subst (Hole.compiled fun J => J.down (W (L i + (n i).size + J.gates.count.size)))
      HFast Γ (mode := mode') (ph := ph) a o (fun i => N i + 1) c t' ∧
        (∀ i, Alg.Lowers (mode := mode) (t' i) (t i) E (a i) (o i) (L i)) ∧
        ∀ d, ForT (mode := mode') (ph := ph) E (2⁻¹ ^ d) (W d) := by
  obtain ⟨s, W, hs, hW, spec⟩ := words.exists_words
  let digits (i) (J : HJob) := L i + (n i).size + J.gates.count.size
  have word : Poly (Γ.all fun _ => HJob) fun p => W (digits p.1 p.2.1) :=
    hW ((hL.un_add hn.un_size).weaken.un_add Poly.var.hjob_gates.hcirc_count.un_size)
  have fast :=
    h.compiled (mode' := mode') (ph' := ph) (D := fun i J => J.down (W (digits i J))) (.hjob_down hs word .var)
    ((word.circ_cost.add (.const 1)).add ((PBd.const 2).mul hs.bd)) (fun _ _ => Nat.le_add_right ..)
    (fun _ _ => HJob.calls_down.le) (fun i J => HJob.cost_down_le.trans (by nlinarith))
    fun i J wf => (wf.mono (ph' := .all) le).down (spec _).wf
  refine ⟨s, W, fast, fun i => .mk (mode := mode)
    (fun once => once.once_compiled (fun _ => Nat.le_add_right ..) fun _ => HJob.Once.down)
    (Alg.total_subst_le (fun J _ => sure_compiled (fun _ => Nat.le_add_right ..) J) fun _ _ => HJob.total_run ..)
    (.subst (sure_compiled fun _ => Nat.le_add_right ..)) (·.subst fun _ => trivial) ?_, spec⟩
  rintro _ _ β rfl rfl env μ below
  have law := fast.dist_of_below below
  let _ := mode
  let _ := Phase.all
  exact (ForT.compiles le spec env _).distWithin (jobs i) (by simpa using mul_half_pow_add_size_le le_rfl (L i)) law

/-- The same with a bound `n i` that is computed; the words are `W i J`. -/
theorem HFast.exists_words (le : mode.Le mode') (h : HFast Γ (mode := mode) (ph := .all) a o N c t)
    (hΓ : (QCtx.of Γ).Ok) (hL : PolyU Γ L) :
    ∃ (s : ℕ) (W : Γ.ι → HJob → Circ (Fin (s + 1))) (n : Γ.ι → ℕ),
      let t' i := (t i).subst (Hole.compiled fun J => J.down (W i J))
      HFast Γ (mode := mode') (ph := ph) a o (fun i => N i + 1) c t' ∧
        ∀ i, Alg.Lowers (mode := mode) (t' i) (t i) E (a i) (o i) (L i) ∧ (t i).events (.on holeAns) ≤ n i ∧
          ∀ J, ForT (mode := mode') (ph := ph) E (2⁻¹ ^ (L i + (n i).size + J.gates.count.size)) (W i J) := by
  obtain ⟨n, hn, jobs⟩ := letI := mode; letI := Phase.all; h.exists_jobs_le hΓ
  obtain ⟨s, W, fast, lowers, spec⟩ := h.exists_words_le (mode' := mode') (ph := ph) (E := E) le hL hn jobs
  exact ⟨s, _, n, fast, fun i => ⟨lowers i, jobs i, fun _ => spec _⟩⟩

end QL
