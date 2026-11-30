/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Stages.Plug.Unit
public import QL.Quantum.Listing.Trusted.Given
public import QLStatement.Base.Tie.Circuit.Gates
public import QL.Quantum.Uniform.Calls.CallsLaw

/-! # The given circuit as one step; jobs as trusted templates and as circuits of the machine -/

public section

namespace QL

open Crypto Matrix Staged Function Ket Common

variable {a o a' o' : ℕ} {Y ι ρ Θ X G G' Λ Λ' ι' : Type}

/-! ## The tree that a row of bits spells -/

theorem BinaryTree.spelt_spec (b : List Bool) :
    ∀ i < (spelt b).prefixCode.length, (spelt b).prefixCode.getD i false = b.getD i false :=
  Classical.epsilon_spec
    (p := fun v : BinaryTree => ∀ i < v.prefixCode.length, v.prefixCode.getD i false = b.getD i false)
    ((exists_prefixCode b.length fun _ => List.getD_eq_default _ _).imp fun _ h i lt => (h i lt).symm)

/-- A template that applies the unitary operator `U` to its wires, whatever `g x` the registers hold. -/
theorem Plug.applies_words [HMode] [Phase] {𝓑 : Plug} {n : ℕ} [Lined (Fin n)] [DecidableEq ρ] {D : HCirc (Fin n) ρ}
    (wf : D.WF a o) {U} (h : D.Applies (𝓑.box a o) U) (unitary : IsUnitary U) {S : Type} [Fintype S] [DecidableEq S]
    (e : S ≃ BitVec n) {bits : S → Fin n → Bool} (same : ∀ u, ((e u)[·]) = bits u) {g : X → ρ → 𝓑.W}
    (inj : g.Injective) : ((𝓑.acts a o _ ρ).hardware Unit True).applies (𝓑.list D) (fun _ => U.submatrix e e)
      (fun p : Σ _ : X, S => some ((), bits p.2, g p.1)) fun p => some ((), bits p.2, g p.1) := by
  classical
  obtain rfl := funext same
  have words : Injective fun u (i : Fin n) => (e u)[i] := (bitsEquiv n).injective.comp e.injective
  refine applies_of_push (z := fun x u => (((e u)[·]), g x)) (fun _ hg => wf.unroll _ (fst_mem_of_mem_list hg))
    ?_ (fun _ => unitary.submatrix e) fun x ψ => ?_
  · rintro ⟨x, u⟩ ⟨x', u'⟩ _ ⟨⟩ q
    obtain ⟨bits, regs⟩ := Prod.mk.inj (Prod.mk.inj (Option.some.inj q)).2
    rw [show u' = u from words bits, show x' = x from inj regs]
  rw [run_list wf]
  funext ⟨z, v⟩
  obtain ⟨z, rfl⟩ := (e.trans (bitsEquiv n)).surjective z
  have pushed (χ : S → ℂ) u : Acts.push (fun u => (fun i : Fin n => (e u)[i], g x)) χ (((e u)[·]), v) =
      if v = g x then χ u else 0 := by
    split_ifs with here
    · exact here ▸ (Injective.of_comp (f := Prod.fst) words).extend_apply ..
    · exact extend_apply' _ _ _ fun ⟨_, p⟩ => here (congrArg Prod.snd p).symm
  refine (h _ (e z) v).trans (.trans ?_ (pushed ..).symm)
  simp only [mulVec, dotProduct, ← e.sum_comp, pushed]
  split_ifs <;> simp

/-! ## A box as a plug -/

namespace Plug

/-- The operator of the box, for any numbers of input and output qubits. -/
@[expose] noncomputable def widen (β : HBox a o) {a' o' : ℕ} (x : Fin a' → Bool) :
    Matrix ((Fin o' → Bool) × β.W) ((Fin o' → Bool) × β.W) ℂ :=
  if h : a = a' ∧ o = o' then h.2 ▸ β.V (h.1 ▸ x) else 1

theorem widen_self (β : HBox a o) (x : Fin a → Bool) : widen β x = β.V x := dite_eq_left ⟨rfl, rfl⟩

theorem isUnitary_widen (β : HBox a o) {a' o' : ℕ} (x : Fin a' → Bool) : IsUnitary (widen β (o' := o') x) := by
  unfold widen
  split
  · obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›
    exact β.unitary x
  · exact .one

/-- A call is one step. -/
@[expose, reducible] noncomputable def single (β : HBox a o) : Plug where
  W := β.W
  zero := β.zero
  adv := β.adv
  nsq_adv := β.nsq_adv
  env := β.env
  len := 1
  V _ := widen β
  unitary _ _ _ := isUnitary_widen β
  alt _ _ _ x := ⟨widen β.flip x, isUnitary_widen β.flip x⟩
  T := β.W
  emb := .refl _
  blank := β.zero
  emb_blank := rfl
  text x := named 0 (step (widen β x))
  text₂ x := named 0 (step (widen β.flip x))

variable {β : HBox a o}

theorem stage_single (i : ℕ) : (single β).stage a o i = β := by
  obtain ⟨⟩ := β
  simp only [stage, HBox.mk.injEq, heq_eq_eq, true_and]
  exact ⟨funext (widen_self _), funext fun x => Subtype.ext (widen_self _ x)⟩

theorem box_single : (single β).box a o = β := by
  obtain ⟨⟩ := β
  simp only [box, part, HBox.mk.injEq, heq_eq_eq, true_and]
  exact ⟨funext fun x => (mul_one _).trans (widen_self _ x),
    funext fun x => Subtype.ext ((mul_one _).trans (widen_self _ x))⟩

theorem socket_single {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] {C : QuantumCircuit G}
    (hC : C.WellFormed) (φ : C.Advice) (E : HEnv) :
    (single (C.box hC φ E)).socket C.inputQubits C.outputQubits = C.socket :=
  congrArg (Socket.mk _ _) (funext fun x => congrArg (fun U => named 0 (step U)) (widen_self _ x))

theorem list_single (D : HCirc ι ρ) : (single β).list D = D.unroll.flatMap fun g => [(g, 0)] :=
  List.flatMap_congr fun g _ => by
    unfold micro
    split <;> rfl

private theorem applies_call (b : Bool) {inp : X → Fin a → Bool} {τ : X → Θ} (inj : Injective fun x => (inp x, τ x)) :
    ((single β).acts a o _ _ (lined := .apart _)).Applies [(.call b (.ofFn .inl) (.ofFn .inr) (), 0)]
      (fun x => ((single β).stage a o 0).dir b (inp x)) ((single β).places₀ inp τ) ((single β).places₀ inp τ) := by
  refine ⟨fun ⟨x, y, w⟩ ⟨x', y', w'⟩ _ e e' => ?_, fun x ⟨y, w⟩ _ e => ?_, by unmeasured⟩
  · obtain ⟨tags, bits, regs⟩ : τ x = τ x' ∧ Sum.elim (inp x) y = Sum.elim (inp x') y' ∧ _ := by
      simpa [places₀] using e.trans e'.symm
    obtain rfl := inj (Prod.ext (funext fun i => congrFun bits (.inl i)) tags)
    obtain rfl : y = y' := funext fun i => congrFun bits (.inr i)
    obtain rfl : w = w' := congrFun regs ()
    rfl
  · obtain rfl := Option.some.inj e
    exact ⟨Finset.univ, fun u => (Sum.elim (inp x) u.1, fun _ => u.2), fun _ _ => Finset.mem_univ _, fun _ _ => rfl,
      act_call_ket _ b _ (y, w)⟩

theorem good_single [Among] (env : Among.ok β.env := by trivial) : (single β).Good a o :=
  have stages (β : HBox a o) : (single β).Stages a o := fun _ _ _ _ inj =>
    .named (n := 0) (.step ⟨applies_call false inj, fun _ => applies_call true inj⟩)
  ⟨stages β, stages β.flip, env⟩

/-- Each gate is carried out by a list of operations of another hardware. -/
theorem Carries.of_single [HMode] [Phase] [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ] [Fintype Λ']
    [Lined ι] {D : HCirc ι ρ} {A B : X → Type} {C : ∀ x, Staged (A x) (B x)} {lay lay'}
    (h : (single β).Carries (Θ := Θ) a o False D C lay lay') (wf : D.WF a o) {O' : Acts G' Λ' ι'}
    {f : HGate ι ρ → List G'} {v : (ι → Bool) × (ρ → β.W) → Λ'} {wire : ι → ι'}
    (hv : v.Injective) (pull : ∀ g ∈ D.unroll, Pulls (O'.run (f g)) v (g.act β))
    (iso : ∀ g ∈ D.unroll, ∀ χ, Quantum.nsq (O'.run (f g) χ) = Quantum.nsq χ) (wires : wire.Injective)
    (bit : ∀ y i, O'.bit (v y) (wire i) = y.1 i) (rows : ∀ r, Lined.Straight r → O'.row fun n => (r n).map wire)
    (other : ∀ j ∉ Set.range wire, ∀ y y' h, O'.bit (v (y, h)) j = O'.bit (v (y', h)) j)
    (rest : ∀ y y' h, O'.rest (v (y, h)) (v (y', h)))
    (plain : O'.Plain := by first | infer_instance | exact ⟨fun _ => trivial⟩)
    (defers : O'.Defers := by first | infer_instance | exact ⟨trivial⟩) (blind : O'.writes = none := by rfl) :
    Compiles (O'.hardware Θ False) (D.unroll.flatMap f) C (fun u => (lay u).map fun y => (y.1, v y.2))
      fun u => (lay' u).map fun y => (y.1, v y.2) := by
  let O := (single β).acts a o ι ρ
  have act (g : HGate ι ρ × ℕ) : O.act g = g.1.act β := by
    have same {β' : HBox a o} (e : β' = β) : HEq (g.1.act β') (g.1.act β) := e ▸ .rfl
    exact eq_of_heq (same (stage_single _))
  have isometry (g : HGate ι ρ × ℕ) (hg : g.1 ∈ D.unroll) ψ : Quantum.nsq (O.act g ψ) = Quantum.nsq ψ :=
    act g ▸ HCirc.WF.nsq_act (C := .of [g.1]) (HCirc.all_of.2 (by simpa using wf.unroll _ hg)) ψ
  let wire' : ι ⊕ ρ × (single β).Bit → ι' := Sum.elim wire fun k => k.2.elim
  have wires' : wire'.Injective := wires.sumElim (fun k => k.2.elim) fun _ k => k.2.elim
  have bit' y : ∀ i, O'.bit (v y) (wire' i) = O.bit y i := Sum.rec (bit y) fun k => k.2.elim
  have rows' r (row : O.row r) : O'.row fun n => (r n).map wire' := by
    have visible := rows _ (Lined.Straight.map row (e := Sum.elim id fun k => k.2.elim) (.of <| by
      rintro d _ _ (step | ⟨-, ⟨⟩⟩)
      exact step))
    convert visible using 2 with n
    rcases r n with _ | _ | ⟨_, ⟨⟩⟩ <;> rfl
  have sim : O.Hom O' False (·.1 ∈ D.unroll) (f ·.1) (fun _ : Unit => v) wire' := .lax (.fixed hv wires' bit' rows'
      (fun j off y y' near => by rw [← y'.eta, ← funext near]; exact other j (fun ⟨i, hi⟩ => off ⟨.inl i, hi⟩) ..)
      fun y y' near => by rw [← y'.eta, ← funext near]; exact rest ..)
    (fun g hg _ => Pulls.pushes (act g ▸ pull _ hg) hv (iso _ hg) (isometry g hg)) False.elim
    fun _ hc => nomatch blind ▸ hc
  simpa [list_single, List.flatMap_assoc] using! Compiles.fixed h sim fun _ => fst_mem_of_mem_list

/-- The wires that are added are blank. -/
theorem bit_pad [DecidableEq ι'] [DecidableEq ρ] [Lined ι'] (e : ι → ι') (j) (off : j ∉ Set.range (Sum.inl ∘ e))
    (y y' : ι → Bool) (h : ρ → β.W) : ((single β).acts a o ι' ρ).bit (HCirc.pad e (y, h)) j =
      ((single β).acts a o ι' ρ).bit (HCirc.pad e (y', h)) j := by
  obtain w | k := j
  · have off : ¬∃ i, e i = w := fun ⟨i, same⟩ => off ⟨i, congrArg Sum.inl same⟩
    exact (extend_apply' y (fun _ => false) w off).trans (extend_apply' y' (fun _ => false) w off).symm
  · rfl

end Plug

/-! ## Jobs that start from zero -/

/-- The job carries out `R`, wires and registers starting in `|0⟩`, and `out` reads the output off the wires. -/
@[expose] def HJob.Tries (J : HJob) (𝓑 : Plug) (a o : ℕ) (out : List Bool → Y) (R : Trial Y) : Prop :=
  ∃ lay, 𝓑.Carries (Θ := Unit) a o False J.gates (fun _ : Unit => R.circuit)
    (fun _ => some ((), fun _ => false, fun _ => 𝓑.zero)) lay ∧ ∀ t, ∀ y ∈ lay ⟨(), t⟩, out (.ofFn y.2.1) = R.out t

/-- Blank wires, and any contents of the registers. -/
private theorem Plug.apart_blank (𝓑 : Plug) (w r : ℕ) : Apart fun p : Σ _ : Unit, Unit × (Fin r → 𝓑.T) =>
    some (((), fun _ => false, 𝓑.emb ∘ p.2.2) : 𝓑.Place Unit (Fin w) (Fin r)) := by
  rintro ⟨_, _, g⟩ ⟨_, _, g'⟩ _ e e'
  obtain rfl : g = g' := 𝓑.emb.injective.comp_left (by simpa using e.trans e'.symm)
  rfl

theorem HJob.Runs.tries {J : HJob} {𝓑 : Plug} {out : List Bool → Y} {R : Caller 𝓑.T J.r Y} (h : J.Runs 𝓑 a o out R) :
    J.Tries 𝓑 a o out (R.trial 𝓑.blank) := by
  obtain ⟨lay, carries, reads⟩ := h
  let ready : Layout (𝓑.Place Unit (Fin J.w) (Fin J.r)) fun _ : Unit => Unit × (Fin J.r → 𝓑.T) := fun p =>
    some ((), fun _ => false, 𝓑.emb ∘ p.2.2)
  have blank : Compiles ((𝓑.acts a o (Fin J.w) (Fin J.r)).hardware Unit False) []
      (fun _ : Unit => Staged.map fun _ : Unit => ((), fun _ => 𝓑.blank))
      (fun _ => some ((), fun _ => false, fun _ => 𝓑.zero)) ready := by
    refine .step ⟨.map (f := fun _ _ => ((), fun _ => 𝓑.blank)) (fun _ _ _ _ => by simp) (𝓑.apart_blank _ _)
      fun _ _ y hy => ⟨y.2, ?_, rfl⟩, False.elim⟩
    obtain rfl := Option.some.inj hy
    simp [ready, comp_def, 𝓑.emb_blank]
  exact ⟨lay, blank.seq carries, fun t y hy => (reads t y hy).2⟩

namespace HJob.Tries

variable {J : HJob} {𝓑 : Plug} {out : List Bool → Y} {R : Trial Y} {Z : Type}

theorem map (h : J.Tries 𝓑 a o out R) (f : Y → Z) : J.Tries 𝓑 a o (fun l => f (out l)) (R.map f) :=
  h.imp fun _ h => ⟨h.1, fun t y hy => congrArg f (h.2 t y hy)⟩

theorem congr (h : J.Tries 𝓑 a o out R) {out' : List Bool → Y}
    (e : ∀ y : Fin J.w → Bool, out' (.ofFn y) = out (.ofFn y)) : J.Tries 𝓑 a o out' R :=
  h.imp fun _ h => ⟨h.1, fun t y hy => (e _).trans (h.2 t y hy)⟩

/-- A circuit without calls. -/
theorem ofJob [Phase] {J : Job} (h : J.Runs out R) (wf : Circ.WF J.gates) : (ofJob J).Tries 𝓑 a o out R := by
  obtain ⟨lay, compiles, reads⟩ := h
  refine ⟨_, .small compiles wf nofun (fun _ _ => 𝓑.zero) id fun _ _ _ => rfl, fun t _ hy => ?_⟩
  obtain ⟨y, hy', rfl⟩ := Option.map_eq_some_iff.1 hy
  exact reads t y hy'

variable [HMode] [Phase]

/-- The job with copies of a unit. -/
theorem fill {T : HUnit a' o'} {hT : T.WF a o} {𝓢 e he} (h : J.Tries (HUnit.plug 𝓑 hT 𝓢 e he) a' o' out R)
    (wf : J.WF a' o') : (J.fill T).Tries 𝓑 a o (fun l => out (l.take J.w)) R := by
  obtain ⟨lay, carries, reads⟩ := h
  refine ⟨_, (congrArg (fun z => 𝓑.Carries a o False _ _ (fun _ => some ((), z)) _) (HUnit.lay_zero _)).mp
    (carries_fill wf carries), fun t _ hy => ?_⟩
  obtain ⟨y, hy', rfl⟩ := Option.map_eq_some_iff.1 hy
  exact (congrArg out (HUnit.take_lay ..)).trans (reads t y hy')

/-- One run of the given circuit. -/
theorem _root_.QL.HJob.Runs.once [Among] (good : 𝓑.Good a o) (x : Fin a → Bool) :
    (once o (.ofFn x)).Runs 𝓑 a o (padTo o) ((𝓑.socket a o).run x) := by
  obtain ⟨x, rfl, rfl⟩ : ∃ (l : List Bool) (h : l.length = a), x = fun k => l.get (k.cast h.symm) :=
    ⟨.ofFn x, List.length_ofFn, by simp⟩
  suffices h : (HJob.once o x).Runs 𝓑 _ o (padTo o) ((𝓑.socket _ o).run x.get) by
    have same {l l' : List Bool} (e : l = l') {R : Caller 𝓑.T 1 _} (h : (HJob.once o l).Runs 𝓑 x.length o (padTo o) R) :
        (HJob.once o l').Runs 𝓑 x.length o (padTo o) R := e ▸ h
    exact same (List.ofFn_get x).symm h
  let nots := ((List.finRange x.length).filter (x.get ·)).map (·.natAdd o)
  have nodup : nots.Nodup := ((List.nodup_finRange _).filter _).map (Fin.natAdd_injective ..)
  let ins := (List.finRange x.length).map (Fin.natAdd o)
  let outs := (List.finRange o).map (Fin.castAdd x.length)
  have wf : Gate.Ports x.length o ins outs :=
    (HCirc.all_of.1 (wf_once o x) _ (List.mem_append_right _ (.head _))).2
  let input (k : Fin (o + x.length)) := false ^^ decide (k ∈ nots)
  have ne (k : Fin x.length) (i : Fin o) : k.natAdd o ≠ i.castAdd _ := fun e => by simp [Fin.ext_iff] at e; omega
  have ⟨_, length, _, distinct, _⟩ := wf
  have read (u) : Gate.read o outs (Gate.put outs u input) = u := Gate.read_put length distinct u
  let lay : Layout (𝓑.Place Unit (Fin (o + x.length)) (Fin 1)) fun _ : Unit => (Fin o → Bool) × (Fin 1 → 𝓑.T) :=
    fun p => some ((), Gate.put outs p.2.1 input, 𝓑.emb ∘ p.2.2)
  have apart : Apart lay := by
    rintro ⟨_, u, g⟩ ⟨_, u', g'⟩ _ e e'
    obtain ⟨bits, regs⟩ := Prod.mk.inj (Prod.mk.inj (Option.some.inj (e.trans e'.symm))).2
    obtain rfl : u = u' := (read u).symm.trans ((congrArg _ bits).trans (read u'))
    obtain rfl : g = g' := 𝓑.emb.injective.comp_left regs
    rfl
  have called := good.call (k := (0 : Fin 1)) wf (fun _ : Unit => ()) (fun _ => input) (fun _ _ => 𝓑.zero) fun _ _ _ _
    _ => rfl
  rw [show Gate.read x.length ins input = x.get from funext fun k => by simp [Gate.read, nots, ins, input]] at called
  have one (w : 𝓑.W) : update (fun _ : Fin 1 => 𝓑.zero) 0 w = fun _ => w := funext fun k => by simp [k.fin_one_eq_zero]
  simp only [one] at called
  let e := (Equiv.refl (Fin o → Bool)).prodCongr (Equiv.funUnique (Fin 1) 𝓑.T)
  let start : Layout (𝓑.Place Unit (Fin (o + x.length)) (Fin 1)) fun _ : Unit => Unit × (Fin 1 → 𝓑.T) :=
    fun p => some ((), fun _ => false, 𝓑.emb ∘ p.2.2)
  have written : Compiles ((𝓑.acts x.length o _ _).hardware Unit False) (𝓑.list (.of (nots.map (.ccx []))))
      (fun _ : Unit => beside (Staged.map fun (_ : Unit) (_ : Fin o) => false)) start lay := by
    refine .onFst (.step
      ⟨.map (f := fun _ _ _ => false) (fun _ _ _ _ => rfl) (fun ⟨⟨_, g⟩, u⟩ ⟨⟨_, g'⟩, u'⟩ _ e e' => ?_)
        fun g _ _ hy => ⟨(Gate.put outs (fun _ : Fin o => false) input, 𝓑.emb ∘ g.2), rfl, ?_⟩, False.elim⟩)
      (𝓑.apart_blank _ _) apart
    · cases apart ⟨(), u, g⟩ ⟨(), u', g'⟩ _ e e'
      rfl
    obtain rfl := Option.some.inj hy
    have blank : Gate.read o outs input = fun _ => false := funext fun k => by simp [Gate.read, outs, input, nots, ne]
    rw [← blank, Gate.put_read wf.2.1]
    exact Plug.run_flips (HCirc.flips_nots nodup) (HCirc.wf_nots _) ..
  refine ⟨lay, ?_, fun t _ hy => ?_⟩
  · have whole := written.seq (Compiles.renamed (fun _ => e) (fun _ => e.symm) apart apart
      (Compiles.forget called False.elim))
    refine .settled id ?_ (fun _ => .inl rfl) (fun _ => .inl rfl) fun _ _ _ _ _ => rfl
    have both : 𝓑.list (HJob.once o x).gates =
        𝓑.list (.of (nots.map (.ccx []))) ++ 𝓑.list (.of [.call false ins outs (0 : Fin 1)]) := by
      simp [Plug.list, HJob.once, nots, ins, outs, comp_def]
    rw [both]
    exact whole
  · obtain rfl := Option.some.inj hy
    refine ⟨rfl, funext fun k => ?_⟩
    have first (y : Fin (o + x.length) → Bool) : padTo o (.ofFn y) k = Gate.read o outs y k := by
      simp [Gate.read, outs, padTo, k.2.trans_le (Nat.le_add_right ..)]
      rfl
    exact (first _).trans (congrFun (read t.1) k)

end HJob.Tries

/-! ## The distribution of the output -/

variable [HMode] [Phase] {β : HBox a o}

/-- A template that carries out `R.circuit` from the wires `u`, the box being one step: the output has the distribution
that the text gives it. -/
theorem Plug.Carries.hasLaw {r : ℕ} [Fintype ι] [DecidableEq ι] [Lined ι] {D : HCirc ι (Fin r)}
    (wf : D.WF a o) {R : Caller β.W r Y} {u : ι → Bool} {lay} {out : (ι → Bool) → Y}
    (h : (single β).Carries (Θ := Unit) a o False D (fun _ : Unit => R.circuit) (fun p => some ((), u, p.2.2)) lay)
    (read : ∀ t, ∀ y ∈ lay ⟨(), t⟩, out y.2.1 = R.out t.1) : R.HasLaw β.adv ((D.law β u).map out) := by
  classical
  have all := Acts.fuse_forward h
  choose F z supp places run using fun g => all.run () ((), g) _ rfl
  let place (q : R.T × β.Regs r) := ((lay ⟨(), q⟩).map (·.2)).getD (u, fun _ => β.zero)
  have lies q (hq : q ∈ Finset.univ.biUnion F) : lay ⟨(), q⟩ = some ((), place q) := by
    obtain ⟨g, -, hg⟩ := Finset.mem_biUnion.1 hq
    simp [place, places g q hg]
  have off q (hq : q ∉ Finset.univ.biUnion F) g : R.circuit.mat q ((), g) = 0 :=
    not_not.1 (mt (supp g q) fun mem => hq (Finset.mem_biUnion.2 ⟨g, Finset.mem_univ _, mem⟩))
  have start : tensorOfTwo (Ket.ket u) (tensorOfFamily fun _ : Fin r => β.adv) =
      ∑ g : β.Regs r, tensorOfFamily (fun _ => β.adv) g • Amp.ket (u, g) :=
    funext fun ⟨y, g⟩ => by simp [tensorOfTwo, Amp.ket, Pi.single_apply, ite_and]
  have acts : ((single β).acts a o ι _).run ((single β).list D) = D.act β :=
    (run_list wf).trans (eq_of_heq (congr_arg_heq D.act box_single))
  have state : D.start β u = ∑ q ∈ Finset.univ.biUnion F, Caller.after R.circuit β.adv q • Amp.ket (place q) := by
    rw [HCirc.start, ← acts, start, map_sum]
    simp only [map_smul, run, Caller.after, mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_unique,
      Finset.sum_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => .trans (Finset.sum_congr rfl fun q hq => ?_)
      (Finset.sum_subset (Finset.subset_biUnion_of_mem F (Finset.mem_univ g)) fun q _ hq => ?_)
    · simp [place, places g q hq, smul_smul, mul_comm]
    · simp [not_not.1 (mt (supp g q) hq)]
  have : Nonempty β.W := ⟨β.zero⟩
  rw [HCirc.law, PMF.map_comp]
  refine Caller.HasLaw.of_sum (wf.nsq_start ..) state (fun q hq q' hq' same => ?_) (fun q hq => ?_)
    fun q hq => read q _ (lies q hq)
  · exact eq_of_heq (Sigma.mk.inj (all.apart _ _ _ (lies q hq) (same ▸ lies q' hq'))).2
  · simp [Caller.after, mulVec, dotProduct, off q hq]

/-- The output of a job has the distribution that the text gives it. -/
theorem HJob.Runs.hasLaw {J : HJob} {out : List Bool → Y} {R : Caller β.W J.r Y}
    (h : J.Runs (.single β) a o out R) (wf : J.WF a o) : R.HasLaw β.adv ((J.law β).map out) := by
  obtain ⟨_, run, read⟩ := h
  rw [HJob.law_eq, PMF.map_comp]
  exact Plug.Carries.hasLaw wf run fun t y hy => (read t y hy).2

/-- The output of a unit has the distribution that the text gives it. -/
theorem HUnit.RunsOn.hasLaw {T : HUnit a' o'} {code : X → Fin a' → Bool}
    {R : X → Caller β.W T.r (Fin o' → Bool)} (h : T.RunsOn (.single β) a o code R) (wf : T.WF a o) (x) :
    (R x).HasLaw β.adv ((T.box wf β).law (code x)) := by
  obtain ⟨_, run, read⟩ := h
  rw [HUnit.law_box]
  exact Plug.Carries.hasLaw (R := R x) (u := Sum.elim (code x) fun _ => false) wf.wf
    (Compiles.pull run (φ := fun _ : Unit => x) (injective_of_subsingleton _))
    fun t y hy => (read x t y hy).2

theorem HUnit.Runs.hasLaw {T : HUnit a' o'} {R : (Fin a' → Bool) → Caller β.W T.r (Fin o' → Bool)}
    (h : T.Runs (.single β) a o R) (wf : T.WF a o) (x) : (R x).HasLaw β.adv ((T.box wf β).law x) :=
  RunsOn.hasLaw h wf x

end QL
