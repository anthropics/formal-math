/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Uniform.Template.Stg
public import QL.Quantum.Uniform.Calls.QTrial

/-! # Uniform templates that are measured, stage by stage

`HCalls Q a o N c r P R`: a uniform template carries out `R 𝓑 j`, and the outputs that occur satisfy `P j`. -/

public section

namespace QL

open QL.BinaryTree Staged Function

variable {Q Q' : QCtx} {a o N N' c c' r r' : Q.par.ι → ℕ} {X Y Z : Q.all.ι → Type} [∀ j, Enc (X j)] [∀ j, Enc (Y j)]
  [∀ j, Enc (Z j)] {P P₁ : ∀ j, Y j → Prop} {P' : ∀ j, Z j → Prop} {tight : Tally}

/-- Every code begins with the encoding of the output, which satisfies `P`. -/
@[expose]
def Codes.Leads {κ : Type} {T : Plug → κ → Type} (τ : Codes (κ := fun _ => κ) T) {Y : κ → Type} [∀ j, Enc (Y j)]
    (out : ∀ 𝓑 j, T 𝓑 j → Y j) (P : ∀ j, Y j → Prop) : Prop :=
  ∀ 𝓑 j t v, τ 𝓑 j t = some v → v.hd = enc (out 𝓑 j t) ∧ P j (out 𝓑 j t)

/-- A uniform template carries out `R 𝓑 j`. -/
structure HCalls (Q : QCtx) [HMode] [ph : Phase] [Among] (a o N c r : Q.par.ι → ℕ) {Y : Q.all.ι → Type}
    [∀ j, Enc (Y j)] (P : ∀ j, Y j → Prop) (R : ∀ (𝓑 : Plug) j, Caller 𝓑.T (r (Q.π j)) (Y j)) (tight : Tally := ⊤) :
    Prop where
  occ : Q.Occ Y P
  built : ∃ τ, HStg Q False a o N c r (.when (A := fun _ => Unit) ⊤) τ (fun 𝓑 j => (R 𝓑 j).circuit) tight ∧
    τ.Leads (fun 𝓑 j => (R 𝓑 j).out) P

theorem PolyU.fin_var {Γ : Ctx} {r : Γ.ι → ℕ} (hr : PolyU Γ r) :
    PolyU (Γ.ext (fun i => Fin (r i)) fun _ _ => True) fun p => p.2.1 := by poly

namespace Caller

variable {W : Type} {n n' : ℕ} {S : ℕ → Type} {R : Caller W n (S 0)} {L : ∀ l, S l → Caller W n' (S (l + 1))}
  {τ : R.T → Option BinaryTree} {σ : ∀ l y, (L l y).T → Option BinaryTree}

variable (τ σ) in
/-- The code after `l` rounds: the head of the code of the last round, then the codes so far. -/
private def stateCode : ∀ l, (R.states L l).1 → Option BinaryTree
  | 0 => τ
  | l + 1 => fun x => ((stateCode l x.1).bind fun v => (σ l _ x.2).map (v ⫶ ·)).map fun w => w.tl.hd ⫶ w

private theorem stateCode_succ {l x w} (h : stateCode τ σ (l + 1) x = some w) :
    ∃ v v', stateCode τ σ l x.1 = some v ∧ σ l _ x.2 = some v' ∧ w = v'.hd ⫶ (v ⫶ v') := by
  obtain ⟨_, pair, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨v, first, second⟩ := Option.bind_eq_some_iff.1 pair
  obtain ⟨v', last, rfl⟩ := Option.map_eq_some_iff.1 second
  exact ⟨v, v', first, last, rfl⟩

private theorem apart_stateCode (hτ : Apart τ) (hσ : ∀ l y, Apart (σ l y)) : ∀ l, Apart (stateCode τ σ l)
  | 0 => hτ
  | l + 1 => fun ⟨t, u⟩ ⟨t', u'⟩ _ hx hx' => by
    obtain ⟨v, v', first, second, rfl⟩ := stateCode_succ hx
    obtain ⟨_, _, first', second', same⟩ := stateCode_succ hx'
    obtain ⟨rfl, rfl⟩ := cons.inj (cons.inj same).2
    obtain rfl : t = t' := apart_stateCode hτ hσ l _ _ _ first first'
    exact congrArg _ (hσ _ _ _ _ _ second second')

private theorem size_stateCode_le {m₀ m : ℕ} (hτ : ∀ t v, τ t = some v → v.size ≤ m₀)
    (hσ : ∀ l y u v, σ l y u = some v → v.size ≤ m) :
    ∀ l t v, stateCode τ σ l t = some v → v.size ≤ m₀ + l * (2 * m)
  | 0, t, v, h => (hτ t v h).trans (Nat.le_add_right ..)
  | l + 1, x, _, h => by
    obtain ⟨v, v', first, second, rfl⟩ := stateCode_succ h
    have before := size_stateCode_le hτ hσ l _ v first
    have last := hσ _ _ _ v' second
    have head : v'.hd.size ≤ v'.size := by cases v' <;> simp [BinaryTree.hd]
    rw [size_cons, size_cons, Nat.add_mul, one_mul]
    omega

end Caller

/-- A function of the object whose encoding is `part v`, as a function of `v`. -/
private theorem QCtx.Occ.exists_read (hY : Q.Occ Y P) {f : ∀ j, Y j → Z j}
    (hf : Poly (Q.all.ext Y P) fun p => f p.1 p.2.1) {D : Q.all.ι → BinaryTree → Prop} {part : BinaryTree → BinaryTree}
    (hp : Poly (Q.all.ext (fun _ => BinaryTree) D) fun p => part p.2.1)
    (some : ∀ j v, D j v → ∃ y, P j y ∧ enc y = part v) :
    ∃ g : Q.all.ι → BinaryTree → BinaryTree, Poly (Q.all.ext (fun _ => BinaryTree) D) (fun p => g p.1 p.2.1) ∧
      ∀ j v y, D j v → P j y → enc y = part v → g j v = enc (f j y) := by
  classical
  refine ⟨fun j v => if h : D j v then enc (f j (some j v h).choose) else nil,
    PolyT.congr (hf.feed (f := f) Ctx.Le.refl.ext (x := fun p => (some _ _ p.2.2).choose)
      (hp.of_enc fun p => (some _ _ p.2.2).choose_spec.2.symm) fun p => (some _ _ p.2.2).choose_spec.1)
      fun p => by simp only [p.2.2, dite_true]; rfl, fun j v y d occurs e => (dite_eq_left d).trans ?_⟩
  rw [hY.inj j _ y (some j v d).choose_spec.1 occurs ((some j v d).choose_spec.2.trans e.symm)]

private theorem Codes.Leads.further {κ : Type} {T : Plug → κ → Type} {τ : Codes (κ := fun _ => κ) T}
    {T' : ∀ 𝓑 j, T 𝓑 j → Type} {τ' : ∀ 𝓑 j t, T' 𝓑 j t → Option BinaryTree} {Z : κ → Type} [∀ j, Enc (Z j)]
    {out : ∀ 𝓑 j t, T' 𝓑 j t → Z j} {P : ∀ j, Z j → Prop} (h : ∀ 𝓑 j t, (τ 𝓑 j t).isSome → ∀ u v,
      τ' 𝓑 j t u = some v → v.hd = enc (out 𝓑 j t u) ∧ P j (out 𝓑 j t u)) :
    Codes.Leads (fun 𝓑 j t => (τ.pair τ' 𝓑 j t).map fun w => w.tl.hd ⫶ w) (fun 𝓑 j x => out 𝓑 j x.1 x.2) P := by
  intro 𝓑 j x _ code
  obtain ⟨_, pair, rfl⟩ := Option.map_eq_some_iff.1 code
  obtain ⟨_, first, v, second, rfl⟩ := Codes.pair_eq_some.1 pair
  exact h 𝓑 j _ (Option.isSome_of_mem first) _ v second

variable [HMode] [Phase] [Among]

/-- A value that is computed from the code is put in front of it. -/
private theorem HStg.prepend {A B : Plug → Q.all.ι → Type} {α : Codes (κ := fun _ => Q.all.ι) A}
    {β : Codes (κ := fun _ => Q.all.ι) B}
    {C : ∀ 𝓑 j, Staged (A 𝓑 j × 𝓑.Regs (r (Q.π j))) (B 𝓑 j × 𝓑.Regs (r (Q.π j)))}
    (h : HStg Q False a o N c r α β C tight) {f : Q.all.ι → BinaryTree → BinaryTree}
    (hf : Poly (Q.all.ext (fun _ => BinaryTree) fun j v => ∃ 𝓑 u, β 𝓑 j u = some v) fun p => f p.1 p.2.1) :
    HStg Q False a o (fun i => N i + 1) c r α (fun 𝓑 j u => (β 𝓑 j u).map fun v => f j v ⫶ v) C tight := by
  have both : Poly (Q.all.ext (fun _ => BinaryTree) fun j v => ∃ 𝓑 u, β 𝓑 j u = some v) fun p => f p.1 p.2.1 ⫶ p.2.1 :=
    PolyT.cons hf Poly.var
  refine h.recode (f := fun j v => f j v ⫶ v) (g := fun _ => BinaryTree.tl) both (PolyT.tl Poly.var)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    ⟨(h.tgt.small.image (f := fun j v => f j v ⫶ v) both).mono ?_, fun 𝓑 j u u' _ code code' => ?_⟩
  · rintro j _ ⟨𝓑, u, code⟩
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 code
    exact ⟨v, ⟨𝓑, u, hv⟩, rfl⟩
  · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 code
    obtain ⟨_, hv', same⟩ := Option.map_eq_some_iff.1 code'
    exact h.tgt.inj _ _ _ _ _ hv ((cons.inj same).2 ▸ hv')

/-- A further circuit on fresh qubits, controlled by the output so far. -/
private theorem HStg.further {T : Plug → Q.all.ι → Type} {τ : Codes (κ := fun _ => Q.all.ι) T} (hQ : Q.Ok)
    (hτ : Q.Coded τ) {out : ∀ 𝓑 j, T 𝓑 j → Y j} (leads : τ.Leads out P) (hY : Small Q.all Y P)
    {T' : ∀ (_ : Plug) j, Y j → Type} {τ' : ∀ 𝓑 j y, T' 𝓑 j y → Option BinaryTree}
    {C : ∀ 𝓑 j y, Staged (Unit × 𝓑.Regs (r (Q.π j))) (T' 𝓑 j y × 𝓑.Regs (r (Q.π j)))}
    (h : HStg (Q.ext Y P) False a o N c r (.when (A := fun _ => Unit) ⊤) (fun 𝓑 p => τ' 𝓑 p.1 p.2.1)
      fun 𝓑 p => C 𝓑 p.1 p.2.1) :
    HStg Q False a o (fun i => N i + 5) c r τ
      (fun 𝓑 j t => (τ.pair (fun 𝓑 j t => τ' 𝓑 j (out 𝓑 j t)) 𝓑 j t).map fun w => w.tl.hd ⫶ w)
      fun 𝓑 j => map (fun p => (⟨p.1, ()⟩, p.2)) ⨾ .under fun t => C 𝓑 j (out 𝓑 j t) := by
  have occurs 𝓑 j t (ht : (τ 𝓑 j t).isSome) := leads 𝓑 j t _ (Option.some_get ht).symm
  have src := hτ.pair hY h.src (α' := fun _ _ _ (_ : Unit) => some nil) fun 𝓑 j t ht =>
    ⟨_, (occurs 𝓑 j t ht).2, .refl _, fun _ => by simp [Codes.when]; rfl⟩
  have tgt := hτ.pair hY h.tgt (α' := fun 𝓑 j t => τ' 𝓑 j (out 𝓑 j t)) fun 𝓑 j t ht =>
    ⟨_, (occurs 𝓑 j t ht).2, .refl _, fun _ => rfl⟩
  have padded := src.comp (fun _ _ t => ⟨t, ()⟩) fun _ _ _ _ e => congrArg Sigma.fst e
  have ok := hQ.ext hτ.small
  have inp : PolyT (Q.ext _ _).all _ := ⟨.inp, ok.inp⟩
  let κ 𝓑 := Σ j, {t // (τ 𝓑 j t).isSome}
  let lying 𝓑 (p : κ 𝓑) v := tapes [Q.all.inp p.1 ⫶ ((τ 𝓑 p.1 p.2).get p.2.2).hd, v]
  have inner := (h.built.comp (κ' := κ) fun 𝓑 p => ⟨p.1, _, (occurs 𝓑 _ _ p.2.2).2⟩).contents
    (T₀ := Codes.on (κ := κ) (fun _ _ _ => some nil) lying)
    (T₁ := Codes.on (κ := κ) (fun 𝓑 p => τ' 𝓑 p.1 (out 𝓑 p.1 p.2)) lying) (fun 𝓑 p u => ?_) fun 𝓑 p u => ?_
  · have wrapped :=
      HStaging.wrap (κ := κ) (key' := fun 𝓑 p => Q.all.inp p.1 ⫶ (τ 𝓑 p.1 p.2).get p.2.2) (w := fun _ => nil)
      (j := fun 𝓑 p => ⟨p.1, _, 𝓑, _, (Option.some_get p.2.2).symm⟩) inner (Moves.input ok (inp.hd.cons inp.tl.hd))
      (fun _ _ => rfl) (fun _ _ _ => id) (fun _ _ _ _ _ _ _ => rfl) fun 𝓑 p =>
        h.tgt.inj 𝓑 ⟨p.1, _, (occurs 𝓑 _ _ p.2.2).2⟩
    have controlled : HStg Q False a o _ c r _ _ fun 𝓑 j => .under fun t => C 𝓑 j (out 𝓑 j t) :=
      ⟨hQ, src, tgt, h.regs, .control hQ hτ src tgt (fun _ _ => .refl _) (fun _ _ => .refl _) wrapped⟩
    have whole := (relabel hQ padded src h.regs (fun _ _ => (Equiv.sigmaUnique _ fun _ => Unit).symm)
      fun _ _ _ => rfl).seq controlled
    refine ((whole.precode (f := fun _ v => v ⫶ nil) (g := fun _ => BinaryTree.hd) (PolyT.cons Poly.var (.const _))
      (PolyT.hd Poly.var) (fun _ _ _ => rfl) (fun 𝓑 j t => ?_) hτ).prepend (f := fun _ w => w.tl.hd)
      (PolyT.hd (PolyT.tl Poly.var))).mono
      (.const 1) (fun _ => by omega) fun _ => by omega
    simp only [Codes.pair]
    cases τ 𝓑 j t <;> rfl
  · simp only [QCtx.holding, Codes.on, Codes.when, Pi.top_apply, Prop.top_eq_true, ite_true, lying,
      (occurs 𝓑 _ _ p.2.2).1]
    rfl
  · simp only [QCtx.holding, Codes.on, lying, (occurs 𝓑 _ _ p.2.2).1]

namespace HCalls

variable {R R₁ : ∀ (𝓑 : Plug) j, Caller 𝓑.T (r (Q.π j)) (Y j)}

theorem ok (h : HCalls Q a o N c r P R) : Q.Ok := have ⟨_, h, _⟩ := h.built; h.ok

theorem regs (h : HCalls Q a o N c r P R) : PolyU Q.par r := have ⟨_, h, _⟩ := h.built; h.regs

theorem congr (h : HCalls Q a o N c r P R tight) (e : ∀ 𝓑 j, R 𝓑 j = R₁ 𝓑 j) : HCalls Q a o N c r P R₁ tight :=
  funext₂ e ▸ h

/-- Weaker bounds; a polynomial factor of the steps is not counted. -/
theorem mono (h : HCalls Q a o N c r P R tight) {m : Q.par.ι → ℕ} (hm : PBd Q.par m) (hN : ∀ i, N i ≤ N' i * m i)
    (hc : ∀ i, c i ≤ c' i) : HCalls Q a o N' c' r P R := ⟨h.occ, h.built.imp fun _ h => ⟨h.1.mono hm hN hc, h.2⟩⟩

/-- `mono` with the same number of calls, which stay counted. -/
theorem steps (h : HCalls Q a o N c r P R tight) {m : Q.par.ι → ℕ} (hm : PBd Q.par m) (hN : ∀ i, N i ≤ N' i * m i)
    (hc : ∀ i, c i = c' i) : HCalls Q a o N' c' r P R tight :=
  ⟨h.occ, h.built.imp fun _ h => ⟨h.1.steps hm hN hc, h.2⟩⟩

/-- A weaker bound for the calls, with what is then known of the numbers of calls and tests. -/
theorem more {tight' : Tally} (h : HCalls Q a o N c r P R tight) (hc : ∀ i, c i ≤ c' i)
    (le : ∀ i u, (c i, u) ∈ tight → (c' i, u) ∈ tight') : HCalls Q a o N c' r P R tight' :=
  ⟨h.occ, h.built.imp fun _ h => ⟨h.1.recount fun i u counted calls => ⟨calls.trans (hc i), le i u counted⟩, h.2⟩⟩

/-- Less is said of the outputs. -/
theorem imp (h : HCalls Q a o N c r P R tight) (occ : Q.Occ Y P₁) (le : ∀ j y, P j y → P₁ j y) :
    HCalls Q a o N c r P₁ R tight :=
  ⟨occ, h.built.imp fun _ h => ⟨h.1, fun 𝓑 j t v code => (h.2 𝓑 j t v code).imp_right (le _ _)⟩⟩

/-- The output is read off the register, on which the basis states with `S j` occur. -/
theorem read {S : ∀ j, X j → Prop} {C : ∀ 𝓑 j, Staged (Unit × 𝓑.Regs (r (Q.π j))) (X j × 𝓑.Regs (r (Q.π j)))}
    (h : HStg Q False a o N c r (.when (A := fun _ => Unit) ⊤) (.when S) C tight) (hX : Q.Occ X S)
    {out : ∀ j, X j → Y j}
    (ho : Poly (Q.all.ext X S) fun p => out p.1 p.2.1) (occ : Q.Occ Y P) (maps : ∀ j x, S j x → P j (out j x)) :
    HCalls Q a o (fun i => N i + 1) c r P (fun 𝓑 j => ⟨X j, C 𝓑 j, out j⟩) tight := by
  obtain ⟨g, hg, same⟩ := hX.exists_read ho (D := fun j v => ∃ 𝓑 u, Codes.when S 𝓑 j u = some v) (part := id) .var
    fun j v ⟨_, u, code⟩ => ⟨u, Codes.when_eq_some.1 code⟩
  refine ⟨occ, _, h.prepend hg, fun 𝓑 j x w code => ?_⟩
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 code
  have ⟨occurs, e⟩ := Codes.when_eq_some.1 hv
  exact ⟨same j v x ⟨𝓑, x, hv⟩ occurs e, maps j x occurs⟩

/-- Prepare a state, measure the register, and read the output off the outcome; the outcomes that occur satisfy
`S' j`. -/
theorem born {S S' : ∀ j, X j → Prop} {C : ∀ 𝓑 j, Staged (Unit × 𝓑.Regs (r (Q.π j))) (X j × 𝓑.Regs (r (Q.π j)))}
    (h : HStg Q False a o N c r (.when (A := fun _ => Unit) ⊤) (.when S) C tight) (hX : Q.Occ X S')
    (le : ∀ j x, S' j x → S j x) (occurs : ∀ 𝓑 j p q, (C 𝓑 j).mat q p ≠ 0 → S' j q.1) {out : ∀ j, X j → Y j}
    (ho : Poly (Q.all.ext X S') fun p => out p.1 p.2.1) (occ : Q.Occ Y P) (maps : ∀ j x, S' j x → P j (out j x)) :
    HCalls Q a o (fun i => N i + 1) c r P (fun 𝓑 j => .born (C 𝓑 j) (out j)) tight :=
  read (h.settled (fun _ j x => by by_cases s : S' j x <;> simp [Codes.when, s, le])
    fun 𝓑 j p q ne _ => by simp [Codes.when, occurs 𝓑 j p q ne]) hX ho occ maps

/-- No qubit; the output is computed from the input. -/
theorem pure (hQ : Q.Ok) {y : ∀ j, Y j} (hy : Poly Q.all y) (occ : Q.Occ Y P) (holds : ∀ j, P j (y j)) :
    HCalls Q a o (fun _ => 1) (fun _ => 0) (fun _ => 0) P fun _ j => .of (.pure (y j)) :=
  read (.idle hQ QCtx.Occ.unit.when (.const _)) .unit hy.weaken occ fun j _ _ => holds j

/-- A circuit without calls. -/
theorem of {R : ∀ j, Trial (Y j)} (h : QTrial Q R) (occ : Q.Occ Y P) (le : ∀ j y, (R j).Occurs y → P j y) :
    HCalls Q a o (fun _ => 1) (fun _ => 0) (fun _ => 0) P fun _ j => .of (R j) := by
  obtain ⟨code, _, written, h⟩ := h
  refine ⟨occ, _, HStg.small (A := fun _ => Coded fun _ : Unit => nil) (B := fun j => Coded (code j)) h,
    fun _ j t v e => ?_⟩
  obtain ⟨occurs, rfl⟩ := (Codes.when_eq_some (A := fun j => Coded (code j))).1 e
  exact ⟨(written j t occurs).2, le j _ ⟨t, (written j t occurs).1, rfl⟩⟩

/-- A classical step on the output. -/
theorem map (h : HCalls Q a o N c r P R tight) {f : ∀ j, Y j → Z j} (hf : Poly (Q.all.ext Y P) fun p => f p.1 p.2.1)
    (occ : Q.Occ Z P') (maps : ∀ j y, P j y → P' j (f j y)) :
    HCalls Q a o (fun i => N i + 1) c r P' (fun 𝓑 j => (R 𝓑 j).map (f j)) tight := by
  obtain ⟨τ, built, leads⟩ := h.built
  obtain ⟨g, hg, same⟩ := h.occ.exists_read hf (D := fun j v => ∃ 𝓑 u, τ 𝓑 j u = some v) (part := BinaryTree.hd)
    (PolyT.hd Poly.var) fun j v ⟨𝓑, t, code⟩ => ⟨_, (leads 𝓑 j t v code).2, (leads 𝓑 j t v code).1.symm⟩
  refine ⟨occ, _, built.prepend hg, fun 𝓑 j t _ code => ?_⟩
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 code
  exact ⟨same j v _ ⟨𝓑, t, hv⟩ (leads 𝓑 j t v hv).2 (leads 𝓑 j t v hv).1.symm, maps j _ (leads 𝓑 j t v hv).2⟩

/-- The value `v j y` is a part of the encoding of the output `y`. -/
theorem shown (h : HCalls Q a o N c r P R tight) {v : ∀ j, Y j → BinaryTree} (path : List Bool)
    (part : ∀ j y, P j y → (enc y).part? path = some (v j y)) (left : ∀ b ∈ path, b = false := by decide) :
    HCalls Q a o N c r P (fun 𝓑 j => (R 𝓑 j).shown (v j)) tight := by
  obtain ⟨τ, built, leads⟩ := h.built
  refine ⟨h.occ, τ, built.seq (.holds built.ok built.tgt built.regs (path.length + 1) (fun 𝓑 j p u code => ?_) _),
    leads⟩
  obtain ⟨e, occurs⟩ := leads 𝓑 j _ u code
  exact .of_hd (e ▸ part j _ occurs) left

/-- The output of one template is a part of the input of the next, which has further registers. -/
theorem bind (h : HCalls Q a o N c r P R) {L : ∀ (𝓑 : Plug) j, Y j → Caller 𝓑.T (r' (Q.π j)) (Z j)}
    (hL : HCalls (Q.ext Y P) a o N' c' r' (fun p => P' p.1) fun 𝓑 p => L 𝓑 p.1 p.2.1) (occ : Q.Occ Z P') :
    HCalls Q a o (fun i => N i + (N' i + 5)) (fun i => c i + c' i) (fun i => r i + r' i) P'
      fun 𝓑 j => (R 𝓑 j).bind (L 𝓑 j) := by
  classical
  obtain ⟨τ, built, leads⟩ := h.built
  obtain ⟨τ', built', leads'⟩ := hL.built
  have hr := built.regs.un_add built'.regs
  let σ 𝓑 j y (u : (L 𝓑 j y).T) := if hy : P j y then τ' 𝓑 ⟨j, y, hy⟩ u else none
  have later := HStg.codes (Q := Q.ext Y P) (built'.onRegs hr (e := fun _ => Fin.natAddEmb _)
    (built.regs.weaken.un_add (PolyU.fin_var built'.regs))) (β₁ := fun 𝓑 p => σ 𝓑 p.1 p.2.1) (fun _ _ _ => rfl)
      fun _ p _ => by simp only [σ, p.2.2, dite_true]
  have whole := (built.onRegs hr (e := fun _ => Fin.castAddEmb _) (PolyU.fin_var built.regs)).seq
    (.further (T' := fun 𝓑 j y => (L 𝓑 j y).T) (τ' := σ)
      (C := fun 𝓑 j y => onRegs (Fin.natAddEmb _) (L 𝓑 j y).circuit) built.ok built.tgt leads h.occ.small later)
  refine ⟨occ, _, whole, .further (out := fun 𝓑 j t => (L 𝓑 j _).out) fun 𝓑 j t ht u v code => ?_⟩
  exact leads' 𝓑 ⟨j, _, (leads 𝓑 j t _ (Option.some_get ht).symm).2⟩ u v ((dite_eq_left _).symm.trans code)

/-- The input is computed by a larger circuit. -/
theorem via {a o N c r : Q'.par.ι → ℕ} {Y : Q'.all.ι → Type} [∀ j, Enc (Y j)] {P : ∀ j, Y j → Prop}
    {R : ∀ (𝓑 : Plug) j, Caller 𝓑.T (r (Q'.π j)) (Y j)} (h : HCalls Q' a o N c r P R tight) (hQ : Q.Ok) {φ₀ φ}
    (H : Q.Hom Q' φ₀ φ) {R' : ∀ (𝓑 : Plug) j, Caller 𝓑.T (r (φ₀ (Q.π j))) (Y (φ j))}
    (e : ∀ 𝓑 j, HEq (R 𝓑 (φ j)) (R' 𝓑 j) := by exact fun _ _ => .rfl) :
    HCalls Q (fun i => a (φ₀ i)) (fun i => o (φ₀ i)) (fun i => N (φ₀ i) + 1) (fun i => c (φ₀ i)) (fun i => r (φ₀ i))
      (fun j => P (φ j)) R' tight := by
  obtain ⟨τ, built, leads⟩ := h.built
  have cast {W Y : Type} {n n' : ℕ} (same : n = n') (S : Caller W n Y) :
      ∃ C : Staged (Unit × (Fin n' → W)) (S.T × (Fin n' → W)), HEq S.circuit C ∧
        ∀ S' : Caller W n' Y, HEq S S' → S' = ⟨S.T, C, S.out⟩ := by
    subst same
    exact ⟨_, .rfl, fun _ e => (eq_of_heq e).symm⟩
  choose C hC same using fun 𝓑 j => cast (congrArg r (H.comm j)) (R 𝓑 (φ j))
  exact congr (R := fun 𝓑 j => ⟨_, C 𝓑 j, (R 𝓑 (φ j)).out⟩)
    ⟨h.occ.le H.all, _, built.via hQ H hC, fun 𝓑 j => leads 𝓑 (φ j)⟩ fun 𝓑 j =>
      (same 𝓑 j _ (e 𝓑 j)).symm

/-- The `l`-th of `n` blocks of further registers. -/
private abbrev block (r : ℕ) {n r' : ℕ} (l : Fin n) : Fin r' ↪ Fin (r + n * r') :=
  ((Embedding.sectR l _).trans finProdFinEquiv.toEmbedding).trans (Fin.natAddEmb r)

/-- `n` rounds; the output of a round is a part of the input of the next. The round `l` has `d i l` calls. -/
theorem rounds {n : Q.par.ι → ℕ} {S : Q.all.ι → ℕ → Type} [∀ j l, Enc (S j l)] {P : ∀ j l, S j l → Prop}
    {R : ∀ (𝓑 : Plug) j, Caller 𝓑.T (r (Q.π j)) (S j 0)} {d : Q.par.ι → ℕ → ℕ}
    {L : ∀ (𝓑 : Plug) j l, S j l → Caller 𝓑.T (r' (Q.π j)) (S j (l + 1))} (hn : PolyU Q.par n) (hr' : PolyU Q.par r')
    (h₀ : HCalls Q a o N c r (P · 0) R)
    (hL : HCalls ((Q.round n).ext (fun p => S p.1 p.2.1.n) fun p => P p.1 p.2.1.n) (fun p => a p.1) (fun p => o p.1)
      (fun p => N' p.1) (fun p => d p.1 p.2.1.n) (fun p => r' p.1) (fun p => P p.1.1 (p.1.2.1.n + 1))
      fun 𝓑 p => L 𝓑 p.1.1 p.1.2.1.n p.2.1)
    (occ : (Q.round n).Occ (fun p => S p.1 (p.2.1.n + 1)) fun p => P p.1 (p.2.1.n + 1)) :
    HCalls Q a o (fun i => N i + n i * (N' i + 6)) (fun i => c i + ∑ l ∈ Finset.range (n i), d i l)
      (fun i => r i + n i * r' i) (fun j => P j (n (Q.π j))) fun 𝓑 j => (R 𝓑 j).iter (L 𝓑 j) (n (Q.π j)) := by
  classical
  obtain ⟨τ, built, leads⟩ := h₀.built
  obtain ⟨τ', built', leads'⟩ := hL.built
  have hQ := built.ok
  have hr := built.regs.un_add (hn.un_mul hr')
  let σ 𝓑 j l y (u : (L 𝓑 j l y).T) := if h : l < n (Q.π j) ∧ P j l y then τ' 𝓑 ⟨⟨j, ⟨l⟩, h.1⟩, y, h.2⟩ u else none
  let code 𝓑 j := Caller.stateCode (τ 𝓑 j) (σ 𝓑 j)
  have occurs {𝓑 j l y u v} (h : σ 𝓑 j l y u = some v) : ∃ h : l < n (Q.π j) ∧ P j l y,
      τ' 𝓑 ⟨⟨j, ⟨l⟩, h.1⟩, y, h.2⟩ u = some v := Option.dite_none_right_eq_some.1 h
  have leading 𝓑 j l : ∀ t v, code 𝓑 j l t = some v →
      v.hd = enc (((R 𝓑 j).states (L 𝓑 j) l).2 t) ∧ P j l (((R 𝓑 j).states (L 𝓑 j) l).2 t) := by
    cases l with
    | zero => exact leads 𝓑 j
    | succ l =>
      intro x _ hx
      obtain ⟨_, v, -, last, rfl⟩ := Caller.stateCode_succ hx
      obtain ⟨h, last⟩ := occurs last
      exact leads' 𝓑 ⟨⟨j, ⟨l⟩, h.1⟩, _, h.2⟩ _ v last
  have small : Small (Q.round n).all (fun p => S p.1 p.2.1.n) fun p => P p.1 p.2.1.n := by
    obtain ⟨_, hm, le⟩ := Small.rounds_le hQ hn h₀.occ.small occ.small
    exact .of_le hm.weaken fun p => le p.1 _ p.2.2.le
  obtain ⟨m₀, h0, le₀⟩ := built.tgt.small
  obtain ⟨_, hm, le⟩ := built'.tgt.small
  obtain ⟨_, hm, le₁⟩ := hm.of_ext small
  obtain ⟨m, hm, le₂⟩ := hm.of_ext (.of_le (hQ.pbd hn.bd) fun _ l hl => (size_ofUnary l.n).trans_le hl)
  have apart 𝓑 j l y : Apart (σ 𝓑 j l y) := fun _ _ _ h h' =>
    built'.tgt.inj 𝓑 _ _ _ _ (occurs h).2 (occurs h').2
  have short 𝓑 j l y u v (h : σ 𝓑 j l y u = some v) : v.size ≤ m j :=
    ((le _ v ⟨𝓑, _, (occurs h).2⟩).trans (le₁ ..)).trans (le₂ ..)
  have now : (Q.round n).Coded fun 𝓑 p => code 𝓑 p.1 p.2.1.n := by
    refine ⟨.of_le (h0.add ((hQ.pbd hn.bd).mul ((PBd.const 2).mul hm))).weaken ?_,
      fun 𝓑 p => Caller.apart_stateCode (built.tgt.inj 𝓑 _) (apart 𝓑 _) _⟩
    rintro p v ⟨𝓑, t, h⟩
    exact (Caller.size_stateCode_le (fun t v h => le₀ _ v ⟨𝓑, t, h⟩) (short 𝓑 _) _ t v h).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ p.2.2.le) _)
  have later := HStg.codes (Q := (Q.round n).ext (fun p => S p.1 p.2.1.n) fun p => P p.1 p.2.1.n)
    (built'.onRegs hr.weaken (e := fun p => block (r p.1) ⟨p.2.1.n, p.2.2⟩)
      (built.regs.weaken.weaken.un_add ((PolyU.fin_var built'.regs).un_add (hr'.weaken.weaken.un_mul Poly.var.weaken))))
    (β₁ := fun 𝓑 p => σ 𝓑 p.1.1 p.1.2.1.n p.2.1) (fun _ _ _ => rfl) fun _ p _ => by
      have : p.1.2.1.n < n (Q.π p.1.1) ∧ P p.1.1 p.1.2.1.n p.2.1 := ⟨p.1.2.2, p.2.2⟩
      simp only [σ, this, dite_true, and_self]
  have first : Codes.Leads (κ := (Q.round n).all.ι) (fun 𝓑 p => code 𝓑 p.1 p.2.1.n) (Y := fun p => S p.1 p.2.1.n)
      (fun 𝓑 p => ((R 𝓑 p.1).states (L 𝓑 p.1) p.2.1.n).2) fun p => P p.1 p.2.1.n := fun 𝓑 p => leading 𝓑 p.1 p.2.1.n
  have round := HStg.further (Q := Q.round n) (a := fun p => a p.1) (o := fun p => o p.1) (N := fun p => N' p.1)
    (c := fun p => d p.1 p.2.1.n) (r := fun p => r p.1 + n p.1 * r' p.1) (T' := fun 𝓑 p y => (L 𝓑 p.1 p.2.1.n y).T)
    (τ' := fun 𝓑 p => σ 𝓑 p.1 p.2.1.n)
    (C := fun 𝓑 p y => onRegs (block (r (Q.π p.1)) ⟨p.2.1.n, p.2.2⟩) (L 𝓑 p.1 p.2.1.n y).circuit)
    (hQ.round n) now first small (by convert later)
  let V 𝓑 j l : Staged (((R 𝓑 j).states (L 𝓑 j) l).1 × 𝓑.Regs (r (Q.π j) + n (Q.π j) * r' (Q.π j)))
      (((R 𝓑 j).states (L 𝓑 j) (l + 1)).1 × _) := if h : l < n (Q.π j) then .map (fun p => (⟨p.1, ()⟩, p.2)) ⨾
    under fun t => onRegs (block _ ⟨l, h⟩) (L 𝓑 j l (((R 𝓑 j).states (L 𝓑 j) l).2 t)).circuit else step 0
  have last := HStg.congr (Q := Q.round n) round (C₁ := fun 𝓑 p => V 𝓑 p.1 p.2.1.n) fun 𝓑 p => by
    simp only [V, show p.2.1.n < n (Q.π p.1) from p.2.2, dite_true]
    rfl
  have whole := HStg.chain (r := fun i => r i + n i * r' i) (A := fun _ _ => Unit)
    (S := fun 𝓑 j l => ((R 𝓑 j).states (L 𝓑 j) l).1) (σ := code) (E := fun 𝓑 j => (R 𝓑 j).rounds (L 𝓑 j) (n (Q.π j)))
    (V := V) (M := fun i _ => N' i + 5) (d := d) hn (fun _ _ _ => rfl)
    (built.onRegs hr (e := fun _ => Fin.castAddEmb _) (PolyU.fin_var built.regs)) last fun _ _ _ => Tally.add_sum_mem
  exact ⟨.rounds hQ hn h₀.occ occ, _, whole.mono (.const 1) (by simp) (by simp), fun 𝓑 j => leading 𝓑 j _⟩

/-- All rounds have the same number of calls. -/
theorem iter {n : Q.par.ι → ℕ} {S : Q.all.ι → ℕ → Type} [∀ j l, Enc (S j l)] {P : ∀ j l, S j l → Prop}
    {R : ∀ (𝓑 : Plug) j, Caller 𝓑.T (r (Q.π j)) (S j 0)}
    {L : ∀ (𝓑 : Plug) j l, S j l → Caller 𝓑.T (r' (Q.π j)) (S j (l + 1))} (hn : PolyU Q.par n) (hr' : PolyU Q.par r')
    (h₀ : HCalls Q a o N c r (P · 0) R)
    (hL : HCalls ((Q.round n).ext (fun p => S p.1 p.2.1.n) fun p => P p.1 p.2.1.n) (fun p => a p.1) (fun p => o p.1)
      (fun p => N' p.1) (fun p => c' p.1) (fun p => r' p.1) (fun p => P p.1.1 (p.1.2.1.n + 1))
      fun 𝓑 p => L 𝓑 p.1.1 p.1.2.1.n p.2.1)
    (occ : (Q.round n).Occ (fun p => S p.1 (p.2.1.n + 1)) fun p => P p.1 (p.2.1.n + 1)) :
    HCalls Q a o (fun i => N i + n i * (N' i + 6)) (fun i => c i + n i * c' i) (fun i => r i + n i * r' i)
      (fun j => P j (n (Q.π j))) fun 𝓑 j => (R 𝓑 j).iter (L 𝓑 j) (n (Q.π j)) :=
  (rounds (d := fun i _ => c' i) hn hr' h₀ hL occ).mono (.const 1) (fun _ => (mul_one _).ge) fun _ => by simp

end HCalls

end QL
