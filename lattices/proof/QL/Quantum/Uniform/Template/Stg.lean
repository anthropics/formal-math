/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Uniform.Calls.HoleTapes
import QL.Quantum.Uniform.Rules
import QL.Quantum.Stages.Rules.Mat

/-! # Uniform templates, stage by stage

`HStg Q rev a o N c r α β C`: a uniform template with `c` calls, `N · poly` steps and `r` registers carries out the
staged circuit `C 𝓑 j`, whatever circuit `𝓑` is called. The basis states on the wires that occur have the codes `α`
before and `β` afterward. If `rev` holds, the inverse template carries out the inverse circuit. -/

public section

namespace QL

open Crypto Matrix QL.BinaryTree Staged Function
open scoped Kronecker

section Tapes

variable {Γ : Ctx} {rev : Prop} {a o N c r : Γ.ι → ℕ} {κ : Plug → Type} {φ : ∀ 𝓑, κ 𝓑 → Γ.ι}
  {key key' : ∀ 𝓑, κ 𝓑 → BinaryTree} {A B : ∀ 𝓑, κ 𝓑 → Type} {α : Codes A} {β : Codes B}
  {C : ∀ 𝓑 k, Staged (A 𝓑 k × 𝓑.Regs (r (φ 𝓑 k))) (B 𝓑 k × 𝓑.Regs (r (φ 𝓑 k)))} {tight : Tally} [HMode] [Phase] [Among]

private theorem coded (inj : ∀ 𝓑 k, Apart (α 𝓑 k)) : (Taped.templates a o).Coded
    (A := fun 𝓑 (p : κ 𝓑 × (UnaryNumber → 𝓑.W)) => A 𝓑 p.1 × 𝓑.Regs (r (φ 𝓑 p.1))) (fun 𝓑 p u => 𝓑.put u.2 p.2)
      fun 𝓑 p u => α 𝓑 p.1 u.1 :=
  fun _ _ _ _ _ e e' regs => Prod.ext (inj _ _ _ _ _ e e') (Plug.put_injective _ regs)

/-- `Taped.Stages.wrap` for templates. -/
theorem HStaging.wrap {J : Type} {par : J → Γ.ι} {x y w : J → BinaryTree} {j : ∀ 𝓑, κ 𝓑 → J}
    (h : HStaging Γ rev a o N c r φ key C (α.on fun 𝓑 k v => tapes [y (j 𝓑 k), v])
      (β.on fun 𝓑 k v => tapes [y (j 𝓑 k), v]) tight)
      (m : Runs Γ (κ := J × BinaryTree) (fun p => par p.1) (fun p => .ket (lay (tapes [x p.1, p.2])))
      fun p => .ket (lay (tapes [x p.1, p.2, w p.1, y p.1])))
    (hj : ∀ 𝓑 k, par (j 𝓑 k) = φ 𝓑 k) (keys : ∀ 𝓑 k k', x (j 𝓑 k) = x (j 𝓑 k') → key' 𝓑 k = key' 𝓑 k')
    (inj : ∀ 𝓑 k, Apart (α 𝓑 k)) (inj' : ∀ 𝓑 k, Apart (β 𝓑 k)) :
    HStaging Γ rev a o (fun i => N i + 1) c r φ key' C (α.on fun 𝓑 k v => tapes [x (j 𝓑 k), v])
      (β.on fun 𝓑 k v => tapes [x (j 𝓑 k), v]) tight :=
  have apart {A : ∀ 𝓑, κ 𝓑 → Type} {α : Codes A} (inj : ∀ 𝓑 k, Apart (α 𝓑 k)) := (coded (r := r) (φ := φ) inj).apart
    (key := (key' · ·.1)) (t := fun 𝓑 p v => tapes [x (j 𝓑 p.1), v]) (fun _ _ _ _ _ e => keys _ _ _ (congrFun e 0))
    fun _ _ _ _ e => congrFun e 1
  Taped.Stages.wrap HMade.wraps (j := fun 𝓑 (p : κ 𝓑 × _) => j 𝓑 p.1) h m (fun _ _ => hj ..)
    (fun _ _ _ _ => keys _ _ _) (apart inj)
    (apart inj')

end Tapes

variable {Q Q' : QCtx} {rev : Prop} {a o N N' c c' r r' : Q.par.ι → ℕ} {A B D : Plug → Q.all.ι → Type}
  {α α₁ : Codes (κ := fun _ => Q.all.ι) A} {β β₁ : Codes (κ := fun _ => Q.all.ι) B}
  {γ : Codes (κ := fun _ => Q.all.ι) D} {tight tight' tight'' : Tally}

/-- The codes are different and have polynomial size. -/
structure QCtx.Coded (Q : QCtx) {A : Plug → Q.all.ι → Type} (α : Codes (κ := fun _ => Q.all.ι) A) : Prop where
  small : Small Q.all (fun _ => BinaryTree) fun j v => ∃ 𝓑 u, α 𝓑 j u = some v
  inj : ∀ 𝓑 j, Apart (α 𝓑 j)

/-- The input lies on the first tape, the code on the second. -/
abbrev QCtx.holding (Q : QCtx) {A : Plug → Q.all.ι → Type} (α : Codes (κ := fun _ => Q.all.ι) A) :
    ∀ 𝓑, Contents (A 𝓑) := α.on fun _ j v => tapes [Q.all.inp j, v]

open Classical in
/-- The basis states with `P j` occur, in their encodings. -/
@[expose] noncomputable def Codes.when {κ : Type} {A : κ → Type} [∀ j, Enc (A j)] (P : ∀ j, A j → Prop) :
    Codes (E := Plug) (κ := fun _ => κ) fun _ => A := fun _ j u => if P j u then some (enc u) else none

theorem Codes.when_eq_some {κ : Type} {A : κ → Type} [∀ j, Enc (A j)] {P : ∀ j, A j → Prop} {𝓑 j u v} :
    Codes.when P 𝓑 j u = some v ↔ P j u ∧ enc u = v := by simp [Codes.when]

/-- The code of the control, then the code of the register. -/
@[expose] def Codes.pair {κ : Plug → Type} {K : ∀ 𝓑, κ 𝓑 → Type} {A : ∀ 𝓑 k, K 𝓑 k → Type} (ν : Codes K)
    (α : ∀ 𝓑 k x, A 𝓑 k x → Option BinaryTree) : Codes fun 𝓑 k => Σ x, A 𝓑 k x :=
  fun 𝓑 k p => (ν 𝓑 k p.1).bind fun v => (α 𝓑 k p.1 p.2).map (v ⫶ ·)

theorem Codes.pair_eq_some {κ : Plug → Type} {K : ∀ 𝓑, κ 𝓑 → Type} {A : ∀ 𝓑 k, K 𝓑 k → Type} {ν : Codes K}
    {α : ∀ 𝓑 k x, A 𝓑 k x → Option BinaryTree} {𝓑 k p w} :
    ν.pair α 𝓑 k p = some w ↔ ∃ v, ν 𝓑 k p.1 = some v ∧ ∃ v', α 𝓑 k p.1 p.2 = some v' ∧ v ⫶ v' = w := by
  simp [Codes.pair, Option.bind_eq_some_iff]

namespace QCtx

theorem Coded.apart (h : Q.Coded α) (𝓑) : (Q.holding α 𝓑).Apart Q.all.inp :=
  Codes.apart_on (key := fun _ => Q.all.inp) h.inj (fun _ _ _ _ _ e => congrFun e 0) (fun _ _ _ _ e => congrFun e 1) 𝓑

theorem Coded.le {A : Plug → Q'.all.ι → Type} {α : Codes (κ := fun _ => Q'.all.ι) A} (h : Q'.Coded α)
    {φ : Q.all.ι → Q'.all.ι} (hφ : Q.all.Le Q'.all φ) : Q.Coded fun 𝓑 j => α 𝓑 (φ j) :=
  ⟨h.small.le hφ, fun _ _ => h.inj _ _⟩

theorem Occ.when {A : Q.all.ι → Type} [∀ j, Enc (A j)] {P : ∀ j, A j → Prop} (h : Q.Occ A P) :
    Q.Coded (.when P) := by
  obtain ⟨m, hm, le⟩ := h.small
  refine ⟨⟨m, hm, fun j v ⟨_, u, e⟩ => ?_⟩, fun _ j u u' _ e e' => ?_⟩
  · obtain ⟨occurs, rfl⟩ := Codes.when_eq_some.1 e
    exact le j u occurs
  · exact h.inj j u u' (Codes.when_eq_some.1 e).1 (Codes.when_eq_some.1 e').1
      ((Codes.when_eq_some.1 e).2.trans (Codes.when_eq_some.1 e').2.symm)

theorem Coded.comp (h : Q.Coded α) (e : ∀ 𝓑 j, B 𝓑 j → A 𝓑 j) (inj : ∀ 𝓑 j, (e 𝓑 j).Injective) :
    Q.Coded fun 𝓑 j u => α 𝓑 j (e 𝓑 j u) :=
  ⟨h.small.mono fun _ _ ⟨𝓑, _, code⟩ => ⟨𝓑, _, code⟩, fun _ _ _ _ _ p q => inj _ _ (h.inj _ _ _ _ _ p q)⟩

/-- The codes `α` are known when the value `y 𝓑 j x` of the control is given. -/
theorem Coded.pair {K : Plug → Q.all.ι → Type} {ν : Codes (κ := fun _ => Q.all.ι) K} (hν : Q.Coded ν)
    {Y : Q.all.ι → Type} [∀ j, Enc (Y j)] {P : ∀ j, Y j → Prop} (hY : Small Q.all Y P)
    {A : Plug → (Q.ext Y P).all.ι → Type} {α : Codes (κ := fun _ => (Q.ext Y P).all.ι) A} (hα : (Q.ext Y P).Coded α)
    {A' : ∀ 𝓑 j, K 𝓑 j → Type} {α' : ∀ 𝓑 j x, A' 𝓑 j x → Option BinaryTree}
    (same : ∀ 𝓑 j x, (ν 𝓑 j x).isSome → ∃ (y : _) (hy : P j y) (e : A' 𝓑 j x ↪ A 𝓑 ⟨j, y, hy⟩),
      ∀ u, α' 𝓑 j x u = α 𝓑 _ (e u)) : Q.Coded (ν.pair α') := by
  obtain ⟨_, hm, le⟩ := hα.small
  obtain ⟨_, hm, le'⟩ := hm.of_ext hY
  obtain ⟨_, hc, le''⟩ := hν.small
  refine ⟨.of_le (hc.add hm) fun j _ ⟨𝓑, p, code⟩ => ?_, fun 𝓑 j ⟨x, u⟩ ⟨x', u'⟩ _ code code' => ?_⟩
  · obtain ⟨v, hv, v', hv', rfl⟩ := Codes.pair_eq_some.1 code
    obtain ⟨y, hy, e, same⟩ := same 𝓑 j _ (Option.isSome_of_mem hv)
    exact Nat.add_le_add (le'' j v ⟨𝓑, _, hv⟩) ((le ⟨j, y, hy⟩ v' ⟨𝓑, _, same _ ▸ hv'⟩).trans (le' ..))
  · obtain ⟨v, hv, v', hv', rfl⟩ := Codes.pair_eq_some.1 code
    obtain ⟨_, hw, _, hw', ⟨⟩⟩ := Codes.pair_eq_some.1 code'
    obtain rfl : x = x' := hν.inj _ _ _ _ _ hv hw
    obtain ⟨y, hy, e, same⟩ := same 𝓑 j _ (Option.isSome_of_mem hv)
    exact congrArg _ (e.injective (hα.inj _ _ _ _ _ (same _ ▸ hv') (same _ ▸ hw')))

end QCtx

/-- A part of the input is the code of a register. -/
theorem HStaging.control [HMode] [Phase] [Among] (hQ : Q.Ok) {K A₀ B₀ : Plug → Q.all.ι → Type}
    {ν : Codes (κ := fun _ => Q.all.ι) K} (hν : Q.Coded ν) {A B : ∀ 𝓑 j, K 𝓑 j → Type}
    {α : ∀ 𝓑 j x, A 𝓑 j x → Option BinaryTree} {β : ∀ 𝓑 j x, B 𝓑 j x → Option BinaryTree} (hα : Q.Coded (ν.pair α))
    (hβ : Q.Coded (ν.pair β)) (e : ∀ 𝓑 j, (Σ x, A 𝓑 j x) ≃ A₀ 𝓑 j) (e' : ∀ 𝓑 j, (Σ x, B 𝓑 j x) ≃ B₀ 𝓑 j)
    {C : ∀ 𝓑 j x, Staged (A 𝓑 j x × 𝓑.Regs (r (Q.π j))) (B 𝓑 j x × 𝓑.Regs (r (Q.π j)))}
    (h : HStaging Q.par rev a o N c r (κ := fun 𝓑 => Σ j, {x // (ν 𝓑 j x).isSome}) (fun _ p => Q.π p.1)
      (fun 𝓑 p => Q.all.inp p.1 ⫶ (ν 𝓑 p.1 p.2).get p.2.2) (fun 𝓑 p => C 𝓑 p.1 p.2)
      (Codes.on (fun 𝓑 p => α 𝓑 p.1 p.2) fun 𝓑 p v => tapes [Q.all.inp p.1 ⫶ (ν 𝓑 p.1 p.2).get p.2.2, v])
      (Codes.on (fun 𝓑 p => β 𝓑 p.1 p.2) fun 𝓑 p v => tapes [Q.all.inp p.1 ⫶ (ν 𝓑 p.1 p.2).get p.2.2, v]) tight) :
    HStaging Q.par rev a o (fun i => N i + 1) c r (fun _ => Q.π) (fun _ => Q.all.inp)
      (fun 𝓑 j => map (fun p => ⟨((e 𝓑 j).symm p.1).1, ((e 𝓑 j).symm p.1).2, p.2⟩) ⨾ .ctl (C 𝓑 j) ⨾
        map fun p => (e' 𝓑 j ⟨p.1, p.2.1⟩, p.2.2))
      (Q.holding fun 𝓑 j u => ν.pair α 𝓑 j ((e 𝓑 j).symm u))
      (Q.holding fun 𝓑 j u => ν.pair β 𝓑 j ((e' 𝓑 j).symm u)) tight := by
  let κ (𝓑) := Σ j, {x // (ν 𝓑 j x).isSome}
  let code (𝓑) (p : κ 𝓑) : BinaryTree := (ν 𝓑 p.1 p.2).get p.2.2
  have packed {A : ∀ 𝓑 j, K 𝓑 j → Type} (α : ∀ 𝓑 j x, A 𝓑 j x → Option BinaryTree) 𝓑 (p : κ 𝓑) u :
      ν.pair α 𝓑 p.1 ⟨p.2, u⟩ = (α 𝓑 p.1 p.2 u).map (code 𝓑 p ⫶ ·) := by
    rw [Codes.pair, ← Option.some_get p.2.2]
    rfl
  have inj {A : ∀ 𝓑 j, K 𝓑 j → Type} {α : ∀ 𝓑 j x, A 𝓑 j x → Option BinaryTree} (hα : Q.Coded (ν.pair α)) :=
    coded (a := a) (o := o) (r := r) (φ := fun _ (p : κ _) => Q.π p.1) (α := fun 𝓑 p => α 𝓑 p.1 p.2)
      fun 𝓑 (p : κ 𝓑) u u' _ h h' => eq_of_heq (Sigma.mk.inj (hα.inj 𝓑 p.1 ⟨p.2, u⟩ ⟨p.2, u'⟩ _
        ((packed α 𝓑 p u).trans (congrArg _ h)) ((packed α 𝓑 p u').trans (congrArg _ h')))).2
  have near := Taped.Stages.beside HMade.wraps hQ (j := fun 𝓑 (p : κ 𝓑 × _) => p.1.1) (c := fun 𝓑 p => code 𝓑 p.1)
    (inj hα) (inj hβ) (hα.small.mono ?small) (hβ.small.mono ?small') h
  case small | small' =>
    rintro _ _ ⟨𝓑, p, u, v, rfl, held, rfl⟩
    exact ⟨𝓑, _, (packed _ 𝓑 p.1 u.1).trans (congrArg _ held)⟩
  have named 𝓑 j (x x' : {x // (ν 𝓑 j x).isSome}) (same : Q.all.inp j ⫶ code 𝓑 ⟨j, x⟩ = Q.all.inp j ⫶ code 𝓑 ⟨j, x'⟩) :
      x = x' := Subtype.ext (hν.inj 𝓑 j _ _ _ (Option.some_get x.2).symm
    ((Option.some_get x'.2).symm.trans (congrArg _ (cons.inj same).2.symm)))
  refine .ctl e e' (P := fun 𝓑 j x => (ν 𝓑 j x).isSome) (key' := fun 𝓑 p => Q.all.inp p.1 ⫶ code 𝓑 p)
    (near.contents ?src ?tgt) (fun _ _ _ same => (cons.inj same).1) named ?offSrc ?offTgt
    (hα.comp _ fun _ _ => Equiv.injective _).apart (hβ.comp _ fun _ _ => Equiv.injective _).apart
  case src | tgt =>
    exact fun _ _ _ => by simp only [QCtx.holding, Codes.on, Equiv.symm_apply_apply, packed, Option.map_map, comp_def]
  case offSrc | offTgt => exact fun _ _ _ _ off => by simp [Codes.pair, Option.not_isSome_iff_eq_none.1 off]

/-- A uniform template carries out `C 𝓑 j`; the calls and the tests are counted by `tight`. -/
structure HStg (Q : QCtx) [HMode] [ph : Phase] [Among] (rev : Prop) (a o N c r : Q.par.ι → ℕ)
    {A B : Plug → Q.all.ι → Type} (α : Codes (κ := fun _ => Q.all.ι) A) (β : Codes (κ := fun _ => Q.all.ι) B)
    (C : ∀ 𝓑 j, Staged (A 𝓑 j × 𝓑.Regs (r (Q.π j))) (B 𝓑 j × 𝓑.Regs (r (Q.π j)))) (tight : Tally := ⊤) :
    Prop where
  ok : Q.Ok
  src : Q.Coded α
  tgt : Q.Coded β
  regs : PolyU Q.par r
  built : HStaging Q.par rev a o N c r (fun _ => Q.π) (fun _ => Q.all.inp) C (Q.holding α) (Q.holding β) tight

namespace HStg

variable [HMode] [Phase] [Among] {C C₁ : ∀ 𝓑 j, Staged (A 𝓑 j × 𝓑.Regs (r (Q.π j))) (B 𝓑 j × 𝓑.Regs (r (Q.π j)))}
  {C' : ∀ 𝓑 j, Staged (B 𝓑 j × 𝓑.Regs (r (Q.π j))) (D 𝓑 j × 𝓑.Regs (r (Q.π j)))}

theorem congr (h : HStg Q rev a o N c r α β C tight) (e : ∀ 𝓑 j, C 𝓑 j = C₁ 𝓑 j) :
    HStg Q rev a o N c r α β C₁ tight := funext₂ e ▸ h

theorem codes (h : HStg Q rev a o N c r α β C tight) (e : ∀ 𝓑 j u, α 𝓑 j u = α₁ 𝓑 j u)
    (e' : ∀ 𝓑 j u, β 𝓑 j u = β₁ 𝓑 j u) : HStg Q rev a o N c r α₁ β₁ C tight := funext₃ e ▸ funext₃ e' ▸ h

/-- Weaker bounds; a polynomial factor of the steps is not counted. -/
theorem mono (h : HStg Q rev a o N c r α β C tight) {m : Q.par.ι → ℕ} (hm : PBd Q.par m) (hN : ∀ i, N i ≤ N' i * m i)
    (hc : ∀ i, c i ≤ c' i) : HStg Q rev a o N' c' r α β C :=
  ⟨h.ok, h.src, h.tgt, h.regs, h.built.mono fun _ h => ⟨h.1.mono hm hN hc, fun _ => trivial⟩⟩

/-- `mono` with the same number of calls, which stay counted. -/
theorem steps (h : HStg Q rev a o N c r α β C tight) {m : Q.par.ι → ℕ} (hm : PBd Q.par m) (hN : ∀ i, N i ≤ N' i * m i)
    (hc : ∀ i, c i = c' i) : HStg Q rev a o N' c' r α β C tight :=
  ⟨h.ok, h.src, h.tgt, h.regs, h.built.mono fun _ h => ⟨h.1.mono hm hN fun i => (hc i).le, fun i => hc i ▸ h.2 i⟩⟩

/-- Without calls there is nothing to count, unless the tests are counted. -/
theorem free (h : HStg Q rev a o N c r α β C) (hc : ∀ i, c i = 0 := by exact fun _ => rfl)
    (loose : ∀ t, (0, 0, t, 0) ∈ tight := by
      first | exact fun _ => ⟨rfl, rfl⟩ | exact fun _ => (Pi.single_zero _).symm) :
    HStg Q rev a o N c r α β C tight :=
  ⟨h.ok, h.src, h.tgt, h.regs, h.built.mono fun _ h => ⟨h.1, fun i => by
    have none := Nat.le_zero.1 (hc i ▸ h.1.calls i)
    rw [HCirc.tally, HCirc.kinds_eq_zero none, HCirc.strays_eq_zero none, hc]
    exact loose _⟩⟩

/-- Another bound for the calls, from what was counted. -/
theorem recount (h : HStg Q rev a o N c r α β C tight)
    (le : ∀ i u, (c i, u) ∈ tight → u.1 false + u.1 true ≤ c i → u.1 false + u.1 true ≤ c' i ∧ (c' i, u) ∈ tight') :
    HStg Q rev a o N c' r α β C tight' :=
  ⟨h.ok, h.src, h.tgt, h.regs, h.built.mono fun _ h =>
    have counted i := le i _ (h.2 i) (HCirc.calls_eq_kinds.ge.trans (h.1.calls i))
    ⟨{ h.1 with calls := fun i => HCirc.calls_eq_kinds.trans_le (counted i).1 }, fun i => (counted i).2⟩⟩

/-- The segments together apply the operator of the circuit. -/
theorem fused (h : HStg Q rev a o N c r α β C tight) :
    HStg Q rev a o N c r α β (fun 𝓑 j => .step (C 𝓑 j).mat) tight :=
  ⟨h.ok, h.src, h.tgt, h.regs, h.built.fuse⟩

theorem oneWay (h : HStg Q True a o N c r α β C tight) : HStg Q rev a o N c r α β C tight :=
  ⟨h.ok, h.src, h.tgt, h.regs, h.built.forget fun _ => trivial⟩

/-- Two templates one after the other: the calls `k ≤ c i` of the first are counted exactly, and `d` bounds them
together with those of the second. -/
private theorem joined (h : HStg Q rev a o N c r α β C tight) (h' : HStg Q rev a o N' c' r β γ C' tight')
    {d : Q.par.ι → ℕ} (add : ∀ i u v, (c i, u) ∈ tight → (c' i, v) ∈ tight' →
      (∀ k ≤ c i, k = u.1 false + u.1 true → c' i + k ≤ d i) ∧ (d i, u + v) ∈ tight'') :
    HStg Q rev a o (fun i => N i + N' i) d r α γ (fun 𝓑 j => C 𝓑 j ⨾ C' 𝓑 j) tight'' :=
  ⟨h.ok, h.src, h'.tgt, h.regs, h.built.seq h'.built fun _ _ f f' =>
    ⟨(HFits.append { f.1 with calls _ := le_rfl } f'.1).mono (.const 1) (fun _ => by omega)
      fun i => (add i _ _ (f.2 i) (f'.2 i)).1 _ (f.1.calls i) HCirc.calls_eq_kinds,
    fun i => HCirc.tally_append ▸ (add i _ _ (f.2 i) (f'.2 i)).2⟩⟩

theorem seqWith (h : HStg Q rev a o N c r α β C tight) (h' : HStg Q rev a o N' c' r β γ C' tight')
    (add : ∀ i u v, (c i, u) ∈ tight → (c' i, v) ∈ tight' → (c i + c' i, u + v) ∈ tight'') :
    HStg Q rev a o (fun i => N i + N' i) (fun i => c i + c' i) r α γ (fun 𝓑 j => C 𝓑 j ⨾ C' 𝓑 j) tight'' :=
  h.joined h' fun i u v hu hv => ⟨fun _ _ _ => by omega, add i u v hu hv⟩

/-- The first template has no calls; its bound has served to count its tests. -/
theorem seqFree (h : HStg Q rev a o N c r α β C tight) (h' : HStg Q rev a o N' c' r β γ C' tight')
    (add : ∀ i u v, (c i, u) ∈ tight → (c' i, v) ∈ tight' → u.1 = 0 ∧ (c' i, u + v) ∈ tight'') :
    HStg Q rev a o (fun i => N i + N' i) c' r α γ (fun 𝓑 j => C 𝓑 j ⨾ C' 𝓑 j) tight'' :=
  h.joined h' fun i u v hu hv => ⟨fun _ _ e => by simp [e, (add i u v hu hv).1], (add i u v hu hv).2⟩

theorem seq (h : HStg Q rev a o N c r α β C tight) (h' : HStg Q rev a o N' c' r β γ C' tight) :
    HStg Q rev a o (fun i => N i + N' i) (fun i => c i + c' i) r α γ (fun 𝓑 j => C 𝓑 j ⨾ C' 𝓑 j) tight :=
  h.seqWith h' fun _ _ _ => add_mem

/-- The parameters choose one of two templates. -/
theorem cond {b : Q.par.ι → Bool} (hb : Poly Q.par b) (h : HStg Q rev a o N c r α β C tight)
    (h' : HStg Q rev a o N' c' r α β C₁ tight) : HStg Q rev a o (fun i => N' i + N i)
      (fun i => bif b i then c i else c' i) r α β (fun 𝓑 j => bif b (Q.π j) then C 𝓑 j else C₁ 𝓑 j) tight := by
  obtain ⟨D, f, e⟩ := h.built
  obtain ⟨D', f', e'⟩ := h'.built
  obtain ⟨-, ⟨m, hm, cost⟩, -, -, -, T, P, hT, hP, box⟩ := f.1.append f'.1
  refine ⟨h.ok, h.src, h.tgt, h.regs, fun i => bif b i then D i else D' i, ⟨⟨hb.cond_bool f.1.poly.weakenSub
    f'.1.poly.weakenSub, ⟨m, hm, fun i => le_trans ?cost (cost i)⟩, fun i => ?wf, fun i => ?calls, fun i => ?regs,
    T, P, hT, hP, fun i => ?box⟩, fun i => ?tally⟩, fun 𝓑 i good X Θ ψ τ inj => ?acts⟩ <;> beta_reduce
  case cost => cases b i <;> simp
  case wf => cases b i; exacts [f'.1.wf i, f.1.wf i]
  case calls => cases b i; exacts [f'.1.calls i, f.1.calls i]
  case regs => cases b i; exacts [f'.1.regs i, f.1.regs i]
  case box => cases b i; exacts [(HCirc.all_append.1 (box i)).2, (HCirc.all_append.1 (box i)).1]
  case tally => cases b i; exacts [f'.2 i, f.2 i]
  case acts =>
    simp only [(ψ _).2]
    cases b i
    exacts [e' 𝓑 i good X Θ ψ τ inj, e 𝓑 i good X Θ ψ τ inj]

/-- The inverse circuit. -/
theorem adj (h : HStg Q True a o N c r α β C tight) : HStg Q rev a o N c r β α (fun 𝓑 j => (C 𝓑 j).adj) tight :=
  oneWay ⟨h.ok, h.tgt, h.src, h.regs, h.built.adj fun _ f => ⟨f.1.adj, by simpa using f.2⟩⟩

/-- A value stands in the code from the place `s` on. -/
theorem holds (hQ : Q.Ok) (hα : Q.Coded α) (hr : PolyU Q.par r) {v : ∀ 𝓑 j, A 𝓑 j × 𝓑.Regs (r (Q.π j)) → BinaryTree}
    (s : ℕ) (h : ∀ 𝓑 j p, ∀ u ∈ α 𝓑 j p.1, u.At s (v 𝓑 j p)) (tight : Tally := ⊤) :
    HStg Q rev a o (fun _ => 0) (fun _ => 0) r α α (fun 𝓑 j => .holds (v 𝓑 j)) tight :=
  ⟨hQ, hα, hα, hr, .holds HMade.nil (fun _ _ => rfl) s (fun 𝓑 => (hα.apart 𝓑).templates) fun _ _ p _ held =>
    have ⟨u, code, e⟩ := Option.map_eq_some_iff.1 held; e ▸ h _ _ p u code⟩

/-- That a value is held afterward may be forgotten. -/
theorem unheld {v : ∀ 𝓑 j, B 𝓑 j × 𝓑.Regs (r (Q.π j)) → BinaryTree}
    (h : HStg Q rev a o N c r α β (fun 𝓑 j => C 𝓑 j ⨾ .holds (v 𝓑 j)) tight) : HStg Q rev a o N c r α β C tight := by
  refine ⟨h.ok, h.src, h.tgt, h.regs, h.built.imp (fun _ => id) fun _ 𝓑 i _ h X Θ ψ τ inj => ?_⟩
  obtain ⟨_, _, _, parts, first, held⟩ := Compiles.of_seq (h X Θ ψ τ inj) fun _ => rfl
  exact parts ▸ first.after (held.fuse Plug.run_adj_adj)

/-- The last part of the second circuit is set apart; only basis states that occur are met before it. -/
theorem settled_seq {C'' : ∀ 𝓑 j, Staged (D 𝓑 j × 𝓑.Regs (r (Q.π j))) (D 𝓑 j × 𝓑.Regs (r (Q.π j)))}
    (h : HStg Q False a o N c r α γ (fun 𝓑 j => C 𝓑 j ⨾ C' 𝓑 j ⨾ C'' 𝓑 j) tight) :
    HStg Q False a o N c r α γ (fun 𝓑 j => .settled (C 𝓑 j ⨾ C' 𝓑 j) ⨾ C'' 𝓑 j) tight := by
  refine ⟨h.ok, h.src, h.tgt, h.regs, h.built.imp (fun _ => id) fun _ 𝓑 i _ h X Θ ψ τ inj => ?_⟩
  obtain ⟨_, _, _, parts, first, rest⟩ := Compiles.of_seq (h X Θ ψ τ inj) fun _ => rfl
  obtain ⟨_, _, _, rfl, second, last⟩ := rest.of_seq fun _ => rfl
  rw [parts, ← List.append_assoc]
  refine .seq (.settled id (first.seq second) (fun _ => .inl rfl) (fun _ => .inl rfl) fun x p q ne start => ?_) last
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 start
  obtain ⟨_, _, support, placed, -⟩ := (Acts.fuse_forward (first.seq second)).run x p y hy
  exact placed q (support q ne) ▸ rfl

/-- The same codes, read as members of another type: no gate is needed. -/
theorem relabel (hQ : Q.Ok) (hα : Q.Coded α) (hβ : Q.Coded β) (hr : PolyU Q.par r) (e : ∀ 𝓑 j, A 𝓑 j ≃ B 𝓑 j)
    (same : ∀ 𝓑 j u, β 𝓑 j (e 𝓑 j u) = α 𝓑 j u) (tight : Tally := ⊤) :
    HStg Q rev a o (fun _ => 0) (fun _ => 0) r α β (fun 𝓑 j => .map fun p => (e 𝓑 j p.1, p.2)) tight :=
  ⟨hQ, hα, hβ, hr, .relabel (L := .templates a o) HMade.nil (fun _ _ => rfl)
    (fun 𝓑 (p : Q.all.ι × (UnaryNumber → 𝓑.W)) => (e 𝓑 p.1).prodCongr (.refl (𝓑.Regs (r (Q.π p.1)))))
    (fun 𝓑 => (hα.apart 𝓑).templates) fun 𝓑 p u => ⟨congrArg (Option.map _) (same 𝓑 p.1 u.1), rfl⟩⟩

/-- Nothing happens. -/
theorem idle (hQ : Q.Ok) (hα : Q.Coded α) (hr : PolyU Q.par r) :
    HStg Q rev a o (fun _ => 0) (fun _ => 0) r α α fun _ _ => beside (.map id) := by
  refine ⟨hQ, hα, hα, hr, .of_carries .nil fun 𝓑 i _ X Θ ψ τ g hi inj => ?_⟩
  have places := Plug.apart_places (r := fun x => r (Q.π (ψ x))) (hα.apart 𝓑) inj g
  refine Compiles.onFst (.relabel (fun _ => .refl _) ?_ fun _ _ => rfl) places places
  rintro ⟨⟨x, u⟩, v⟩ ⟨⟨x', u'⟩, v'⟩ _ p q
  cases places _ _ _ p q
  rfl

/-- After the circuit, only the basis states with an amplitude other than zero occur. -/
theorem settled (h : HStg Q False a o N c r α β C tight) (part : ∀ 𝓑 j u, β₁ 𝓑 j u = β 𝓑 j u ∨ β₁ 𝓑 j u = none)
    (occurs : ∀ 𝓑 j p q, (C 𝓑 j).mat q p ≠ 0 → (α 𝓑 j p.1).isSome → (β₁ 𝓑 j q.1).isSome) :
    HStg Q False a o N c r α β₁ (fun 𝓑 j => .settled (C 𝓑 j)) tight :=
  have sub {𝓑 j u v} (e : β₁ 𝓑 j u = some v) : β 𝓑 j u = some v := by grind
  ⟨h.ok, h.src, ⟨h.tgt.small.mono fun _ _ ⟨𝓑, u, e⟩ => ⟨𝓑, u, sub e⟩, fun _ _ _ _ _ e e' =>
    h.tgt.inj _ _ _ _ _ (sub e) (sub e')⟩, h.regs, h.built.settled
      (fun 𝓑 _ u => (part 𝓑 _ u.1).imp (congrArg (Option.map _)) (congrArg (Option.map _)))
      fun 𝓑 _ p q occ ne _ => by simpa using occurs 𝓑 _ p q ne (by simpa using occ)⟩

section Recode

variable {f g : Q.all.ι → BinaryTree → BinaryTree}
  (hf : Poly (Q.all.ext (fun _ => BinaryTree) fun j v => ∃ 𝓑 u, β 𝓑 j u = some v) fun p => f p.1 p.2.1)
  (hg : Poly (Q.all.ext (fun _ => BinaryTree) fun j v => ∃ v', (∃ 𝓑 u, β 𝓑 j u = some v') ∧ f j v' = v) fun p =>
    g p.1 p.2.1) (gf : ∀ j v, (∃ 𝓑 u, β 𝓑 j u = some v) → g j (f j v) = v) (e : ∀ 𝓑 j u, β₁ 𝓑 j u = (β 𝓑 j u).map (f j))

private theorem still (hα : Q.Coded α) :
    HShifts Q.par False a o r (fun _ => Q.π) (fun _ => Q.all.inp) (Q.holding α) (Q.holding α) :=
  .on (J := Q.all.ι × BinaryTree) (par := fun p => Q.π p.1) (s := fun p => tapes [Q.all.inp p.1, p.2])
    ⟨_, .nil, fun _ => Circ.wf_nil, fun _ => rfl⟩ (fun _ j _ v code => ⟨(j, v), v, rfl, rfl, code, rfl⟩) hα.apart nofun

include hf hg gf e

private theorem shifts (hQ : Q.Ok) (hβ : Q.Coded β) (hβ₁ : Q.Coded β₁) :
    HShifts Q.par False a o r (fun _ => Q.π) (fun _ => Q.all.inp) (Q.holding β) (Q.holding β₁) :=
  .on (Moves.of_inverse hQ hβ.small hβ₁.small g hf hg gf
    fun j v ⟨𝓑, u, code⟩ => ⟨𝓑, u, by simp [e, code]⟩)
    (fun 𝓑 j u v code => ⟨⟨j, v, 𝓑, u, code⟩, f j v, rfl, rfl, by simp [e, code], rfl⟩) hβ₁.apart nofun

/-- The codes are changed after the circuit, in polynomial time in both directions. -/
theorem recode (h : HStg Q False a o N c r α β C tight) (hβ₁ : Q.Coded β₁) :
    HStg Q False a o (fun i => N i + 1) c r α β₁ C tight :=
  ⟨h.ok, h.src, hβ₁, h.regs, h.built.around (still h.src) (shifts hf hg gf e h.ok h.tgt hβ₁)⟩

/-- The codes are changed before the circuit. -/
theorem precode (h : HStg Q False a o N c r β₁ γ C' tight) (hβ : Q.Coded β) :
    HStg Q False a o (fun i => N i + 1) c r β γ C' tight :=
  ⟨h.ok, hβ, h.tgt, h.regs, h.built.around (shifts hf hg gf e h.ok hβ h.src) (still h.tgt)⟩

end Recode

section
variable {A B : Q.all.ι → Type} [∀ j, Enc (A j)] [∀ j, Enc (B j)] {P : ∀ j, A j → Prop} {P' : ∀ j, B j → Prop}
  {E : ∀ j, Staged (A j) (B j)}

/-- A circuit without calls. -/
theorem small {_ : Extra} [Extra.Hosted] (h : QStg Q rev P P' E) (hr : PolyU Q.par r := by exact .const _)
    (tight : Tally := ⊤) :
    HStg Q rev a o (fun _ => 1) (fun _ => 0) r (.when P) (.when P') (fun _ j => beside (E j)) tight := by
  refine ⟨h.ok, h.src.when, h.tgt.when, hr,
    (HStaging.beside h.built h.src.apart h.tgt.apart).contents (fun _ _ _ => ?_) fun _ _ _ => ?_⟩
  all_goals exact (congrFun₃ (Codes.ite_on fun j v => tapes [Q.all.inp j, v]) ..).symm

end

/-- The input is computed by a larger circuit. -/
theorem via {a o N c r : Q'.par.ι → ℕ} {A B : Plug → Q'.all.ι → Type} {α : Codes (κ := fun _ => Q'.all.ι) A}
    {β : Codes (κ := fun _ => Q'.all.ι) B}
    {C : ∀ 𝓑 j, Staged (A 𝓑 j × 𝓑.Regs (r (Q'.π j))) (B 𝓑 j × 𝓑.Regs (r (Q'.π j)))}
    (h : HStg Q' rev a o N c r α β C tight) (hQ : Q.Ok) {φ₀ φ} (H : Q.Hom Q' φ₀ φ)
    {C' : ∀ 𝓑 j, Staged (A 𝓑 (φ j) × 𝓑.Regs (r (φ₀ (Q.π j)))) (B 𝓑 (φ j) × 𝓑.Regs (r (φ₀ (Q.π j))))}
    (e : ∀ 𝓑 j, HEq (C 𝓑 (φ j)) (C' 𝓑 j) := by exact fun _ _ => .rfl) :
    HStg Q rev (fun i => a (φ₀ i)) (fun i => o (φ₀ i)) (fun i => N (φ₀ i) + 1) (fun i => c (φ₀ i)) (fun i => r (φ₀ i))
      (fun 𝓑 j => α 𝓑 (φ j)) (fun 𝓑 j => β 𝓑 (φ j)) C' tight := by
  have pulled := h.built.comp (κ' := fun _ => Q.all.ι) fun _ => φ
  have same : (fun j => Q'.π (φ j)) = fun j => φ₀ (Q.π j) := funext H.comm
  have cast {p p' : Q.all.ι → Q'.par.ι} (same : p = p') {E E' T T'} (e : ∀ 𝓑 j, HEq (E 𝓑 j) (E' 𝓑 j))
      (h : HStaging Q'.par rev a o N c r (fun _ => p) (fun _ j => Q'.all.inp (φ j)) (A := fun 𝓑 j => A 𝓑 (φ j))
        (B := fun 𝓑 j => B 𝓑 (φ j)) E T T' tight) :
      HStaging Q'.par rev a o N c r (fun _ => p') (fun _ j => Q'.all.inp (φ j)) E' T T' tight := by
    subst same
    exact h.congr fun 𝓑 j => eq_of_heq (e 𝓑 j)
  exact ⟨hQ, h.src.le H.all, h.tgt.le H.all, h.regs.le H.par, ((cast same e pulled).via H.par).wrap (w := fun _ => nil)
    (j := fun _ j => j) (Moves.input hQ ⟨H.all.inp, h.ok.inp.le H.all⟩) (fun _ _ => rfl) (fun _ _ _ => id)
    (fun _ _ => h.src.inj _ _) fun _ _ => h.tgt.inj _ _⟩

/-- A further input is not read. -/
theorem weaken (h : HStg Q rev a o N c r α β C tight) {X : Q.all.ι → Type} [∀ j, Enc (X j)] {P : ∀ j, X j → Prop}
    (hX : Small Q.all X P) : HStg (Q.ext X P) rev a o (fun i => N i + 1) c r (fun 𝓑 p => α 𝓑 p.1) (fun 𝓑 p => β 𝓑 p.1)
      (fun 𝓑 p => C 𝓑 p.1) tight := h.via (h.ok.ext hX) (.weaken Q X P)

/-- A further parameter is not read. -/
theorem weakenPar (h : HStg Q rev a o N c r α β C tight) {X : Q.par.ι → Type} [∀ i, Enc (X i)]
    {P : ∀ i, X i → Prop} :
    HStg (Q.extPar X P) rev (fun p => a p.1) (fun p => o p.1) (fun p => N p.1 + 1) (fun p => c p.1) (fun p => r p.1)
      (fun 𝓑 p => α 𝓑 p.1) (fun 𝓑 p => β 𝓑 p.1) (fun 𝓑 p => C 𝓑 p.1) tight :=
  h.via (h.ok.extPar X P) (.weakenPar Q X P)

/-- The template on other registers; what is known of the last register is kept if it stays the last one. -/
theorem onRegs (h : HStg Q rev a o N c r α β C tight) (hr : PolyU Q.par r') {e : ∀ i, Fin (r i) ↪ Fin (r' i)}
    (he : PolyU (Q.par.ext (fun i => Fin (r i)) fun _ _ => True) fun p => e p.1 p.2.1)
    (last : tight = ⊤ ∨ ∀ i k, lastRegister (e i k) = lastRegister k := by exact .inl rfl) :
    HStg Q rev a o N c r' α β (fun 𝓑 j => onRegs (e (Q.π j)) (C 𝓑 j)) tight := by
  obtain ⟨D, ⟨fits, counted⟩, H⟩ := h.built.exists_carries
  obtain ⟨f, inj, slots, far, fits⟩ := fits.onRegs h.regs hr (fun i => (e i).injective) he
  have moved i : (c i, ((D i).on id (f i)).tally (UnaryNumber.IsLast (r' i))) ∈ tight := by
    obtain rfl | last := last
    · trivial
    have same (k : UnaryNumber) : UnaryNumber.IsLast (r' i) (f i k) = UnaryNumber.IsLast (r i) k := by
      obtain lt | le := lt_or_ge k.n (r i)
      · exact (congrArg _ (slots i ⟨k.n, lt⟩)).trans (last i ⟨k.n, lt⟩)
      · have := far i k le
        exact (beq_false_of_ne (by omega)).trans (beq_false_of_ne (by omega)).symm
    simpa only [HCirc.tally_on, same] using counted i
  refine ⟨h.ok, h.src, h.tgt, hr, .of_carries ⟨fits, moved⟩ fun 𝓑 i good X Θ ψ τ g hi sep => ?_⟩
  have apartAt {A} {α : Codes (κ := fun _ => Q.all.ι) A} (hα : Q.Coded α) :
      Apart fun u => 𝓑.places τ g (fun x => Q.holding α 𝓑 (ψ x))
        (Equiv.sigmaCongrRight (fun x => (splitRegs (e (Q.π (ψ x)))).symm) u) :=
    fun _ _ _ p q => Equiv.injective _ (Plug.apart_places (hα.apart 𝓑) sep g _ _ _ p q)
  refine Compiles.renamed (fun _ => splitRegs (e _)) (fun _ => (splitRegs (e _)).symm)
    (Plug.apart_places (h.src.apart 𝓑) sep g) (Plug.apart_places (h.tgt.apart 𝓑) sep g)
    (.onFst (Plug.Carries.on injective_id Lined.keeps_id (inj i) ?_) (apartAt h.src) (apartAt h.tgt))
  have slots x : ∀ k : Fin (r (Q.π (ψ x))), f i ⟨k⟩ = ⟨e _ k⟩ := congrArg f (hi x) ▸ slots _
  have far x : ∀ k, r (Q.π (ψ x)) ≤ k.n → r' (Q.π (ψ x)) ≤ (f i k).n := congrArg f (hi x) ▸ far _
  let whole (y : Σ x, {k // k ∉ Set.range (e (Q.π (ψ x)))} → 𝓑.T) (u) : 𝓑.Regs (r' (Q.π (ψ y.1))) :=
    ((splitRegs (e _)).symm (((), u), y.2)).2
  have used y u : whole y u ∘ e _ = u := congrArg (·.1.2) ((splitRegs (e _)).apply_symm_apply (((), u), y.2))
  have idle y u k hk : whole y u k = y.2 ⟨k, hk⟩ := dite_eq_right hk
  have inner := H 𝓑 i good _ (𝓑.Rest (id : Wire → Wire) (f i) Θ) (fun y => ψ y.1)
    (fun y => (τ y.1, fun w => (w.2 ⟨w.1, rfl⟩).elim, 𝓑.put (whole y fun _ => 𝓑.blank) (g y.1) ∘ Subtype.val))
    (fun y => g y.1 ∘ f i) (fun y => hi y.1) ?_
  · convert inner using 2 with p p
    all_goals
      simp only [Plug.places, Option.map_map]
      refine congrArg (Option.map · _) (funext fun v => Prod.ext (Prod.ext rfl (Prod.ext
        (funext fun w => (w.2 ⟨w.1, rfl⟩).elim) (funext fun k => ?_))) (Prod.ext rfl ?_))
      · exact (Plug.put_rest (slots _) (far _) (whole p.1 p.2.2) _).2
          (fun j hj => (idle _ _ j hj).trans (idle _ _ j hj).symm) k k.2
      · exact (Plug.put_comp (slots _) (far _) (whole p.1 p.2.2) _).trans (by rw [used]; rfl)
  · rintro ⟨x, u⟩ ⟨x', u'⟩ same
    obtain ⟨keys, tags, -, regs⟩ : _ ∧ τ x = τ x' ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using same
    obtain rfl := sep (Prod.ext keys tags)
    exact congrArg _ (funext fun k => (idle ⟨x, u⟩ _ k k.2).symm.trans (.trans
      ((Plug.put_rest (slots x) (far x) _ _).1 (fun j hj => congrFun regs ⟨j, hj⟩) k k.2) (idle ⟨x, u'⟩ _ k k.2)))

/-- The same template `n` times, `n` in binary. -/
theorem pow {C : ∀ 𝓑 j, Staged (A 𝓑 j × 𝓑.Regs (r (Q.π j))) (A 𝓑 j × 𝓑.Regs (r (Q.π j)))}
    (h : HStg Q rev a o N c r α α C tight) (hN : PBd Q.par N) {n : Q.par.ι → ℕ} (hn : Poly Q.par n) :
    HStg Q rev a o (fun i => n i * N i) (fun i => n i * c i) r α α
      (fun 𝓑 j => .iter (S := fun _ => _) (fun _ => C 𝓑 j) (n (Q.π j))) tight := by
  obtain ⟨D, f, e⟩ := h.built
  refine ⟨h.ok, h.src, h.src, h.regs, _, ⟨f.1.rep hN hn, fun i => HCirc.tally_rep _ ▸ nsmul_mem (f.2 i) (n i)⟩,
    fun 𝓑 i good X Θ ψ τ inj => ?_⟩
  simp only [(ψ _).2, Plug.list_rep]
  induction n i with
  | zero => exact .relabel (fun _ => .refl _) ((h.src.apart 𝓑).templates.part.inj inj) fun _ _ => rfl
  | succ m ih =>
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
    exact ih.seq (e 𝓑 i good X Θ ψ τ inj)

section Control

variable {K : Q.all.ι → Type} [∀ j, Enc (K j)] {R : ∀ j, K j → Prop} {A B : Plug → ∀ j, K j → Type}
  {α : ∀ 𝓑 j x, A 𝓑 j x → Option BinaryTree} {β : ∀ 𝓑 j x, B 𝓑 j x → Option BinaryTree}
  {C : ∀ 𝓑 j x, Staged (A 𝓑 j x × 𝓑.Regs (r (Q.π j))) (B 𝓑 j x × 𝓑.Regs (r (Q.π j)))} (hQ : Q.Ok) (hK : Q.Occ K R)
  (h : HStg (Q.ext K R) rev a o N c r (fun 𝓑 p => α 𝓑 p.1 p.2.1) (fun 𝓑 p => β 𝓑 p.1 p.2.1)
    (fun 𝓑 p => C 𝓑 p.1 p.2.1) tight)
include hQ hK h

/-- A register controls the template; `e` and `e'` rename the basis states. -/
private theorem split {A₀ B₀ : Plug → Q.all.ι → Type} (e : ∀ 𝓑 j, (Σ x, A 𝓑 j x) ≃ A₀ 𝓑 j)
    (e' : ∀ 𝓑 j, (Σ x, B 𝓑 j x) ≃ B₀ 𝓑 j) : HStg Q rev a o (fun i => N i + 1) c r
      (fun 𝓑 j u => (Codes.when R).pair α 𝓑 j ((e 𝓑 j).symm u))
      (fun 𝓑 j u => (Codes.when R).pair β 𝓑 j ((e' 𝓑 j).symm u))
      (fun 𝓑 j => map (fun p => ⟨((e 𝓑 j).symm p.1).1, ((e 𝓑 j).symm p.1).2, p.2⟩) ⨾ ctl (C 𝓑 j) ⨾
        map fun p => (e' 𝓑 j ⟨p.1, p.2.1⟩, p.2.2)) tight := by
  have occurs {𝓑 j x} (h : (Codes.when R 𝓑 j x).isSome) : R j x := by simpa [Codes.when] using h
  have src := hK.when.pair hK.small h.src fun 𝓑 j x hx => ⟨x, occurs hx, .refl _, fun _ => rfl⟩
  have tgt := hK.when.pair hK.small h.tgt fun 𝓑 j x hx => ⟨x, occurs hx, .refl _, fun _ => rfl⟩
  have code 𝓑 j x hx : (Codes.when R 𝓑 j x).get hx = enc x := by simp [Codes.when]
  refine ⟨hQ, src.comp _ fun _ _ => Equiv.injective _, tgt.comp _ fun _ _ => Equiv.injective _, h.regs,
    .control hQ hK.when src tgt e e' ?_⟩
  simp only [code]
  exact h.built.comp (κ' := fun 𝓑 => Σ j, {x // (Codes.when R 𝓑 j x).isSome}) fun _ p => ⟨p.1, p.2, occurs p.2.2⟩

end Control

/-- A register controls the template; the types of the other registers do not depend on it. -/
theorem guided {K A B : Q.all.ι → Type} [∀ j, Enc (K j)] [∀ j, Enc (A j)] [∀ j, Enc (B j)] {R : ∀ j, K j → Prop}
    {P : ∀ j, K j → A j → Prop} {P' : ∀ j, K j → B j → Prop}
    {C : ∀ 𝓑 j, K j → Staged (A j × 𝓑.Regs (r (Q.π j))) (B j × 𝓑.Regs (r (Q.π j)))} (hQ : Q.Ok) (hK : Q.Occ K R)
    (h : HStg (Q.ext K R) rev a o N c r (.when fun p => P p.1 p.2.1) (.when fun p => P' p.1 p.2.1)
      (fun 𝓑 p => C 𝓑 p.1 p.2.1) tight) :
    HStg Q rev a o (fun i => N i + 1) c r (.when fun j (x : K j × A j) => R j x.1 ∧ P j x.1 x.2)
      (.when fun j (x : K j × B j) => R j x.1 ∧ P' j x.1 x.2) (fun 𝓑 j => guided (C 𝓑 j)) tight := by
  classical
  refine (split (α := fun _ j x u => if P j x u then some (enc u) else none)
    (β := fun _ j x u => if P' j x u then some (enc u) else none) hQ hK h (fun _ _ => Equiv.sigmaEquivProd ..)
    fun _ _ => Equiv.sigmaEquivProd ..).codes (fun _ j u => ?_) fun _ j u => ?_
  all_goals
    simp only [Codes.pair, Codes.when, Equiv.sigmaEquivProd, Equiv.coe_fn_symm_mk]
    by_cases R j u.1 <;> simp [*]
    split <;> simp [*]
    rfl

/-- The templates for `E 0` and `V 0, V 1, …, V (n - 1)` one after the other. -/
theorem chain {n : Q.par.ι → ℕ} {S : Plug → Q.all.ι → ℕ → Type} {σ : ∀ 𝓑 j l, S 𝓑 j l → Option BinaryTree}
    {E : ∀ 𝓑 j l, Staged (A 𝓑 j × 𝓑.Regs (r (Q.π j))) (S 𝓑 j l × 𝓑.Regs (r (Q.π j)))}
    {V : ∀ 𝓑 j l, Staged (S 𝓑 j l × 𝓑.Regs (r (Q.π j))) (S 𝓑 j (l + 1) × 𝓑.Regs (r (Q.π j)))} {M d : Q.par.ι → ℕ → ℕ}
    (hn : PolyU Q.par n) (next : ∀ 𝓑 j l, E 𝓑 j (l + 1) = E 𝓑 j l ⨾ V 𝓑 j l)
    (h₀ : HStg Q rev a o N c r α (fun 𝓑 j => σ 𝓑 j 0) (fun 𝓑 j => E 𝓑 j 0) tight)
    (hV : HStg (Q.round n) rev (fun p => a p.1) (fun p => o p.1) (fun p => M p.1 p.2.1.n) (fun p => d p.1 p.2.1.n)
      (fun p => r p.1) (fun 𝓑 p => σ 𝓑 p.1 p.2.1.n) (fun 𝓑 p => σ 𝓑 p.1 (p.2.1.n + 1))
      (fun 𝓑 p => V 𝓑 p.1 p.2.1.n) tight')
    (add : ∀ i u (v : ℕ → _), (c i, u) ∈ tight → (∀ l < n i, (d i l, v l) ∈ tight') →
      (c i + ∑ l ∈ Finset.range (n i), d i l, u + ∑ l ∈ Finset.range (n i), v l) ∈ tight'') :
    HStg Q rev a o (fun i => N i + ∑ l ∈ Finset.range (n i), (M i l + 1))
      (fun i => c i + ∑ l ∈ Finset.range (n i), d i l) r α (fun 𝓑 j => σ 𝓑 j (n (Q.π j)))
      (fun 𝓑 j => E 𝓑 j (n (Q.π j))) tight'' := by
  have hQ := h₀.ok
  obtain ⟨_, hm, le⟩ := Small.rounds_le (P := fun j l v => ∃ 𝓑 u, σ 𝓑 j l u = some v) hQ hn h₀.tgt.small hV.tgt.small
  have apart 𝓑 j : ∀ l ≤ n (Q.π j), Apart (σ 𝓑 j l)
    | 0, _ => h₀.tgt.inj 𝓑 j
    | l + 1, hl => hV.tgt.inj 𝓑 ⟨j, ⟨l⟩, hl⟩
  have each := hV.built.wrap (key' := fun _ p => Q.all.inp p.1) (j := fun _ p => p) (par := (Q.round n).π)
    (x := fun p => Q.all.inp p.1) (w := fun p : (Q.round n).all.ι => enc p.2.1) (Moves.round hV.ok)
    (fun _ _ => rfl) (fun _ _ _ => id) hV.src.inj hV.tgt.inj
  have counted (F : ℕ → HCirc Wire UnaryNumber) m fixed :
      HCirc.tally ((List.range m).flatMap F) fixed = ∑ l ∈ Finset.range m, (F l).tally fixed := by
    induction m <;> simp [List.range_succ, Finset.sum_range_succ, *]
  refine ⟨hQ, h₀.src, ⟨.of_le hm fun j => le j _ le_rfl, fun 𝓑 j => apart 𝓑 j _ le_rfl⟩, h₀.regs,
    .chain (L := .templates a o) (κ := fun 𝓑 => Q.all.ι × (UnaryNumber → 𝓑.W))
      (S := fun 𝓑 p l => S 𝓑 p.1 l × 𝓑.Regs (r (Q.π p.1))) (W := fun 𝓑 p => E 𝓑 p.1) (fun 𝓑 _ => next 𝓑 _)
      (σ := fun 𝓑 p l u => Q.holding (σ · · l) 𝓑 p.1 u.1) (ζ := fun 𝓑 p _ u => 𝓑.put u.2 p.2) h₀.built
      (made' := HMade (Q.round n).par (fun p => a p.1) (fun p => o p.1) (fun p => M p.1 p.2.1.n + 1)
        (fun p => d p.1 p.2.1.n) (fun p => r p.1) tight')
      (Taped.Stages.comp each fun 𝓑 (p : Σ k : Q.all.ι × (UnaryNumber → 𝓑.W), {l : UnaryNumber // l.n < n (Q.π k.1)}) =>
        (⟨p.1.1, p.2⟩, p.1.2)) fun D G f₀ f =>
    ⟨_, ⟨(f₀.1.append (.iter hn (L := fun i l => M i l + 1) (d := d) (f.1.measure (M' := Q.par) (μ' := fun p => p.1)
      fun _ hm => have ⟨m, hm, le⟩ := hm.of_ext (.of_le hn.bd fun _ l hl => (BinaryTree.size_ofUnary l.n).trans_le hl)
        ⟨m, hm, fun p => le ..⟩))).mono (.const 1) (fun _ => by omega) fun _ => by omega, fun i =>
      HCirc.tally_append ▸ counted .. ▸ add i _ _ (f₀.2 i) fun l hl => by
        simpa only [hl, dite_true] using f.2 ⟨i, ⟨l⟩, hl⟩⟩, fun 𝓑 i => Plug.list_append.trans (congrArg _ ?_)⟩⟩
  simp only [Plug.list, HCirc.unroll, List.flatMap_assoc]
  exact List.flatMap_congr fun _ _ => by split <;> rfl

section Intro

variable {A B : Q.all.ι → Type} [∀ j, Enc (A j)] [∀ j, Enc (B j)] [∀ j, Enc.Injective (A j)] [∀ j, Enc.Injective (B j)]
  (hQ : Q.Ok) (hA : Q.Reg A) (hB : Q.Reg B) (hr : PolyU Q.par r) {D : Q.par.ι → HCirc Wire UnaryNumber}
  (fits : HFits Q.par Q.par (fun i => i) a o N c r D ∧ ∀ i, (c i, (D i).tally (UnaryNumber.IsLast (r i))) ∈ tight)
include hQ hA hB hr fits

/-- A printed step: the template acts on the basis states as `U` says. -/
theorem intro {U : ∀ (𝓑 : Plug) j, Matrix (B j × 𝓑.Regs (r (Q.π j))) (A j × 𝓑.Regs (r (Q.π j))) ℂ}
    (act : ∀ 𝓑 j p h, ∃ F : Finset _, (∀ q, U 𝓑 j q p ≠ 0 → q ∈ F) ∧
      (D (Q.π j)).act (𝓑.box (a (Q.π j)) (o (Q.π j))) (.ket (lay (tapes [Q.all.inp j, enc p.1]), 𝓑.put p.2 h)) =
        ∑ q ∈ F, U 𝓑 j q p • .ket (lay (tapes [Q.all.inp j, enc q.1]), 𝓑.put q.2 h)) :
    HStg Q False a o N c r (.when ⊤) (.when ⊤) (fun 𝓑 j => .step (U 𝓑 j)) tight := by
  have hB : Q.Coded (.when (A := B) ⊤) := (QCtx.Occ.of_small hB).when
  refine ⟨hQ, (QCtx.Occ.of_small hA).when, hB, hr, .of_carries fits fun 𝓑 i good X Θ ψ τ g hi inj => .step
    ⟨⟨Plug.apart_places (hB.apart 𝓑) inj g, fun x p y hy => ?_, by unmeasured⟩, nofun⟩⟩
  obtain rfl := hi x
  obtain rfl : _ = y := by simpa [Plug.places, Codes.when] using hy
  obtain ⟨F, supp, run⟩ := act 𝓑 (ψ x) p (g x)
  rw [Plug.run_list (fits.1.wf _)]
  exact ⟨F, _, supp, fun _ _ => by simp [Plug.places, Codes.when], run⟩

/-- A classical step. -/
theorem moves {f : ∀ (𝓑 : Plug) j, A j × 𝓑.Regs (r (Q.π j)) → B j × 𝓑.Regs (r (Q.π j))}
    (act : ∀ 𝓑 j p h,
      (D (Q.π j)).act (𝓑.box (a (Q.π j)) (o (Q.π j))) (.ket (lay (tapes [Q.all.inp j, enc p.1]), 𝓑.put p.2 h)) =
        .ket (lay (tapes [Q.all.inp j, enc (f 𝓑 j p).1]), 𝓑.put (f 𝓑 j p).2 h)) :
    HStg Q False a o N c r (.when ⊤) (.when ⊤) (fun 𝓑 j => .map (f 𝓑 j)) tight :=
  intro hQ hA hB hr fits fun 𝓑 j p h => ⟨{f 𝓑 j p}, by simp, by simp [act]⟩

end Intro

/-- Two registers are exchanged if the qubit is set. -/
theorem swap (hQ : Q.Ok) (hr : PolyU Q.par r) {k k' : ∀ i, Fin (r i)} (hk : PolyU Q.par fun i => k i)
    (hk' : PolyU Q.par fun i => k' i) (ne : ∀ i, k i ≠ k' i) (allow : HMode.allow) :
    HStg Q False a o (fun _ => 1) (fun _ => 0) r (.when ⊤) (.when ⊤) fun 𝓑 j => .map fun p : Bool × 𝓑.Regs _ =>
      (p.1, bif p.1 then p.2 ∘ Equiv.swap (k (Q.π j)) (k' (Q.π j)) else p.2) := by
  refine moves (tight := ⊤) hQ .bool .bool hr ⟨.single (HGate.poly_swap (.const (Wire.mk 1 0)) hk hk') (.const 1)
    (fun i => ⟨allow, fun e => ne i (UnaryNumber.mk_fin_injective e)⟩) (fun _ => le_rfl) fun i => by simp [HGate.regs],
    fun _ => trivial⟩ fun 𝓑 j ⟨u, g⟩ h => ?_
  rw [Hole.act_single, HGate.act, Hole.funLeft_ket fun p => by cases p.1 ⟨1, 0⟩ <;> simp [comp_def]]
  simp only [lay_bool']
  cases u
  exacts [rfl, congrArg (fun z => HAmp.ket (_, z)) (HGate.extend_swap UnaryNumber.mk_fin_injective (𝓑.emb ∘ g) h ..)]

open Classical in
/-- A gate of the kind `s i` whose controls hold `x j`. -/
theorem slot (hQ : Q.Ok) {s : Q.par.ι → HSlot} (hs : Poly Q.par s)
    (ha : PolyU Q.par fun i => (s i).a) (ho : PolyU Q.par fun i => (s i).o) (allowed : ∀ i, (s i).Allowed)
    {x : ∀ j, Fin (s (Q.π j)).a → Bool} (hx : Poly Q.all x) (hr : PolyU Q.par r) :
    HStg Q False a o (fun _ => 1) (fun _ => 0) r (.when ⊤) (.when ⊤) fun 𝓑 j =>
      .step ((s (Q.π j)).mat 𝓑.env (x j) ⊗ₖ 1) := by
  have hA : Q.Reg fun j => Fin (s (Q.π j)).o → Bool := .pi (.fin (hQ.poly ho)) .bool
  obtain ⟨M, p, w, m⟩ := hQ.exists_spread ha ho hx
  have gate := HFits.single (a := a) (o := o) (c := fun _ => 0) (r := r)
    (hs.slot_gate (.const (Wire.mk 2 0)) (.tapeRow 4 ha) (.tapeRow 2 ho))
    ((PBd.const 1).of_le fun i => by cases s i <;> rfl)
    (fun i => (allowed i).wf_gate _ Hole.ports)
      (fun i => by cases s i <;> rfl)
    (fun i => by cases s i <;> nofun)
    (HBoxed.rows ha ho fun i => by cases s i <;> simp +contextual [HSlot.gate, HGate.named, Gate.wires])
  refine intro (tight := ⊤) hQ hA hA hr ⟨(gate.wrap p w p.adj fun i => (w i).adj).mono (.const 2)
    (fun _ => le_rfl) fun _ => le_rfl, fun _ => trivial⟩ fun 𝓑 j u h =>
      ⟨Finset.univ.map ⟨(·, u.2), Prod.mk_left_injective _⟩, by simp +contextual [one_apply], ?_⟩
  obtain ⟨-, len, -, nd, dis⟩ :=
    Hole.ports (a := (s (Q.π j)).a) (o := (s (Q.π j)).o)
  rw [HCirc.act_append, HCirc.act_append, HCirc.act_small_ket (w _).act_own (m j _), Hole.act_single,
    Hole.slot_ket (Hole.slot_gate _) len nd dis, Hole.read_raw (u := x j) rfl, Hole.read_raw (u := u.1) rfl, map_sum,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  have back : (M (Q.π j)).adj.act (.ket _) = _ := m j v ▸ (w _).act_adj_act _
  rw [Hole.put_raw (u := u.1) rfl, map_smul]
  exact congrArg₂ _ (by simp) ((congrArg (fun T => HCirc.act _ _ (HAmp.ket (Hole.raw T, _))) (by tapes_rfl)).trans
    (HCirc.act_small_ket (w _).adj.act_own back _))

/-- One test: the qubit is flipped if the register `k i` is blank. -/
theorem test [∀ 𝓑 : Plug, DecidableEq 𝓑.T] (hQ : Q.Ok) (hr : PolyU Q.par r) {k : ∀ i, Fin (r i)}
    (hk : PolyU Q.par fun i => k i) (allow : HMode.allow) (one : ∀ i, (c i, 0, 1, 0) ∈ tight) :
    HStg Q False a o (fun _ => 1) c r (.when ⊤) (.when ⊤)
      (fun 𝓑 j => .map fun p : Bool × 𝓑.Regs _ => (p.1 ^^ decide (p.2 (k (Q.π j)) = 𝓑.blank), p.2)) tight := by
  refine moves hQ .bool .bool hr ⟨.single (HGate.poly_zero hk (.const (Wire.mk 1 0))) (.const 1) (fun _ => allow)
    (fun _ => Nat.zero_le _) fun i => by simp [HGate.regs], fun i => ?_⟩ fun 𝓑 j p h => ?_
  · have counted : HCirc.tally (.of [.zero (UnaryNumber.mk (k i)) (Wire.mk 1 0)]) (UnaryNumber.IsLast (r i)) =
        (0, 1, 0) :=
      Prod.ext (funext (Bool.rec rfl rfl)) rfl
    exact counted ▸ one i
  · have held : 𝓑.put p.2 h ⟨k _⟩ = 𝓑.emb (p.2 (k _)) := UnaryNumber.mk_fin_injective.extend_apply _ h (k (Q.π j))
    rw [Hole.act_single, HGate.act, Hole.funLeft_ket fun p => by simp]
    simp [lay_bool, lay_bool', held, ← 𝓑.emb_blank]

/-- A coherent call on the input `x j`, of the second subroutine if `k` holds; its output wires hold the answer. -/
theorem answered (k : Bool) (two : k → HMode.allow ∧ HMode.two) (hQ : Q.Ok) (ha : PolyU Q.par a) (ho : PolyU Q.par o)
    {x : ∀ j, Fin (a (Q.π j)) → Bool} (hx : Poly Q.all x) (one : (1, Pi.single k 1, 0) ∈ tight) :
    HStg Q rev a o (fun _ => 1) (fun _ => 1) (fun _ => 1) (.when ⊤) (.when ⊤) (fun 𝓑 j =>
      Socket.call (o := o (Q.π j)) ⟨𝓑.T, 𝓑.blank, bif k then 𝓑.text₂ else 𝓑.text⟩ (x j) ⨾ holdsBits (·.1)) tight := by
  have hA : Q.Coded (.when (A := fun j => Fin (o (Q.π j)) → Bool) ⊤) :=
    (QCtx.Occ.of_small (QCtx.Reg.pi (.fin (hQ.poly ho)) .bool)).when
  obtain ⟨M, p, w, m⟩ := hQ.exists_spread ha ho hx
  let G i : HGate Wire UnaryNumber := .call false (tapeRow 4 (a i)) (tapeRow 2 (o i)) (UnaryNumber.mk 0) k
  have gate := HFits.single (c := fun _ => 1) (r := fun _ => 1) (g := G)
    (HGate.poly_call (.const false) (.tapeRow 4 ha) (.tapeRow 2 ho) (.const _) (.const k))
    (((ha.bd.add ho.bd).add (.const 1)).of_le fun i => by simp [G, HGate.cost, tapeRow]) (fun _ => ⟨two, Hole.ports⟩)
    (fun _ => le_rfl) (fun i => by simp [G, HGate.regs]) (HBoxed.rows ha ho fun _ _ h => .inr (List.mem_append.1 h))
  have fits := (gate.wrap p w p.adj fun i => (w i).adj).mono (N' := fun _ => 1) (c' := fun _ => 1) (.const 2)
    (fun _ => le_rfl) fun _ => le_rfl
  refine oneWay ⟨hQ, hA, hA, .const _, .of_carries ⟨fits, fun _ => ?_⟩ fun 𝓑 i good X Θ ψ τ g hi inj => ?_⟩
  · simp only [HCirc.tally_append, HCirc.tally_small, zero_add, add_zero]
    exact HCirc.tally.eq_1 _ _ ▸ HCirc.kinds_call ▸ one
  have held (y) : Q.holding (.when (A := fun j => Fin (o (Q.π j)) → Bool) ⊤) 𝓑 (ψ y) =
      fun u => some (tapes [Q.all.inp (ψ y), enc u]) := funext fun _ => by simp [Codes.when]
  simp only [held]
  have ins := funext fun y => congrArg a (hi y)
  have outs := funext fun y => congrArg o (hi y)
  cases k
  · exact good.spread (w i) ins outs (fun y => hi y ▸ m _) inj g
  · exact (good.flip.spread (w i) ins outs (fun y => hi y ▸ m _) inj g).turn
      (by simp [G, HCirc.small, HGate.turn, comp_def])

/-- A coherent call on the input `x j`, of the second subroutine if `k` holds. -/
theorem either (k : Bool) (two : k → HMode.allow ∧ HMode.two) (hQ : Q.Ok) (ha : PolyU Q.par a) (ho : PolyU Q.par o)
    {x : ∀ j, Fin (a (Q.π j)) → Bool} (hx : Poly Q.all x) (one : (1, Pi.single k 1, 0) ∈ tight) :
    HStg Q rev a o (fun _ => 1) (fun _ => 1) (fun _ => 1) (.when ⊤) (.when ⊤) (fun 𝓑 j =>
      Socket.call (o := o (Q.π j)) ⟨𝓑.T, 𝓑.blank, bif k then 𝓑.text₂ else 𝓑.text⟩ (x j)) tight :=
  (answered k two hQ ha ho hx one).unheld

/-- A coherent call on the input `x j`. -/
theorem once (hQ : Q.Ok) (ha : PolyU Q.par a) (ho : PolyU Q.par o) {x : ∀ j, Fin (a (Q.π j)) → Bool}
    (hx : Poly Q.all x) (one : (1, Pi.single false 1, 0) ∈ tight) :
    HStg Q rev a o (fun _ => 1) (fun _ => 1) (fun _ => 1) (.when ⊤) (.when ⊤)
      (fun 𝓑 j => (𝓑.socket _ (o (Q.π j))).call (x j)) tight := either false nofun hQ ha ho hx one

@[inherit_doc once]
theorem call (hQ : Q.Ok) (ha : PolyU Q.par a) (ho : PolyU Q.par o) {x : ∀ j, Fin (a (Q.π j)) → Bool}
    (hx : Poly Q.all x) : HStg Q rev a o (fun _ => 1) (fun _ => 1) (fun _ => 1) (.when ⊤) (.when ⊤)
      fun 𝓑 j => (𝓑.socket _ (o (Q.π j))).call (x j) := once hQ ha ho hx trivial

end HStg

end QL
