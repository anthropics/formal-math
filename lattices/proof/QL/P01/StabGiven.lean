/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Circuits.Sieve
public import QL.P01.Part1.Written.Basic
public import QL.P01.Stab.Sieve
import QL.P01.Stab.GivenPair
import QL.Quantum.Listing.Written.Counted
import QL.Given.Interp.Coin
import QL.P01.Ball.Written
public import QL.P01.Part1.Written.Adjoined
import QL.Quantum.Listing.Trusted.Given
import QL.Data.Sizes.Rules
import QL.Poly.Tactic.Reuse.Unpack
import QL.Witness.Inputs

/-! # Theorem 32.16 for algorithms and circuits that are given as data

`Stab.sieve_circuit` is applied to the family of all parameters; so the polynomial in `T` is the same for all. -/

public section

namespace QL

open Crypto Crypto.Quantum Matrix Ket Staged Sieve F2 Common Stab

variable {𝔤 : Type} [Gates 𝔤]

/-! ## Given circuits -/

namespace Sieve.Circuits

open F2

variable [Enc 𝔤]

theorem reg_input {Γ : Ctx} {n : Γ.ι → ℕ} {D : ∀ i, Circuits (n i) 𝔤} (hD : Poly Γ D) :
    Small Γ (fun i => Fin (D i).a → Bool) ⊤ :=
  have prep : Poly Γ fun i => (D i).prepCircuit := PolyT.hd hD
  QCtx.Reg.pi (Q := .of Γ) (.fin prep.circuit_a) .bool

/-- The hypotheses of Theorem 32.16 on `Prep` and `U`; the gates of `Prep` may be sockets. -/
theorem source [ex : Extra] [Sockets] [Gates.Matrices 𝔤] [Gates.Lawful 𝔤] {Q : QCtx} {n : Q.par.ι → ℕ}
    {D : ∀ i, Circuits (n i) 𝔤} {x : ∀ j, Fin (D (Q.π j)).a → Bool} (hQ : Q.Fine)
    (hn : PolyU Q.par n) (hD : Poly Q.par D) (wf : ∀ i, (D i).WF) (hx : Poly Q.all x) {first second : 𝔤 → Prop}
    (opened : Gates.Native (al := Sockets.allowed) first) (closed : Gates.Native second)
    (uses : ∀ i, (∀ p ∈ (D i).prepGates, first p.gate) ∧ ∀ p ∈ (D i).actGates, second p.gate) {G : Q.all.ι → Type}
    [∀ j, Group (G j)] {e : ∀ j, G j ≃ V (n (Q.π j))} {U : ∀ j, Representation (G j) (Fin (D (Q.π j)).m → Bool)}
    {H : ∀ j, Subgroup (G j)} {ε₁ : Q.all.ι → ℝ}
    (h : ∀ j, (D (Q.π j)).Source (x j) (fun g => Bits.toBools (e j g)) (U j) (H j) (ε₁ j)) :
    Stab.Source Q e (fun j => (D (Q.π j)).action (x j) Bits.toBools) (fun j => (D (Q.π j)).prep (x j)) H ε₁ := by
  refine ⟨⟨⊤, actingOn hQ.ok hD wf hx (.bits (hQ.ok.pbd hn.bd))
      (.lam (.fin (hQ.ok.poly hn).weaken) (by poly [Bits.toBools])) closed fun i => (uses i).2,
    lstg_prep hD wf hx hQ opened fun i => (uses i).1⟩, fun j => ?_,
    fun j => ⟨by simp [prep, count_prepare], fun _ => count_action ..⟩⟩
  exact ⟨_, _, _, (·, fun _ => false), U j, _, (h j).restricts (wf _), fun y => (mat_prep y _).trans (ite_eq_left rfl),
    fun y off => (mat_prep y.1 y.2).trans (ite_eq_right fun same => off ⟨y.1, Prod.ext rfl same.symm⟩),
    nsq_prepare (wf _), (h j).near⟩

end Sieve.Circuits

namespace Stab

/-! ## Computable series -/

section
variable {Q : QCtx} {p : Q.par.ι → SeriesPar} {T : Q.par.ι → ℕ} {X : Q.all.ι → Type} [∀ j, Enc (X j)] {x : ∀ j, X j}

private theorem Computes.single {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {d T} {x : ∀ i, α i}
    {f : ∀ i, β i} (h : Computes d T x f) (i) :
    ∃ P S, ProgramTable.DescribesAt d.1 nofun P d.2 ∧ DeterministicTime P (x i) T (space := S) (· = f i) :=
  have ⟨P, S, described, runs⟩ := h
  ⟨P, S, described, runs i⟩

/-- Products and inverses are computed by the given programs. -/
theorem Coded.of_computes {n : Q.par.ι → ℕ} {mul inv : Q.par.ι → ProgramTable.Table × ℕ}
    {law : ∀ j, Group (V (n (Q.π j)))} (hQ : Q.Ok) (hn : PolyU Q.par n) (hm : Poly Q.par mul) (hi : Poly Q.par inv)
    (hT : PolyU Q.par T) (hx : Poly Q.all x)
    (products : ∀ j, Computes (mul (Q.π j)) (T (Q.π j)) (fun a : Elt (law j) × Elt (law j) => (x j, a))
      fun a => a.1 * a.2)
    (inverses : ∀ j, Computes (inv (Q.π j)) (T (Q.π j)) (fun a : Elt (law j) => (x j, a)) fun a => a⁻¹) :
    Coded Q fun j => Elt.code (law j) :=
  .of hQ hn
    (.of_described (hQ.poly hm).weaken (hQ.poly hT).weaken (hx.weaken.mk .var) fun a => (products a.1).single a.2.1)
    (.of_described (hQ.poly hi).weaken (hQ.poly hT).weaken (hx.weaken.mk .var) fun a => (inverses a.1).single a.2.1)

theorem computable (hQ : Q.Ok) (hp : Poly Q.par p) (hT : PolyU Q.par T) (hx : Poly Q.all x)
    (le : ∀ i, (p i).n ≤ T i ∧ (p i).ℓ + muBelow (p i).μ (p i).ℓ ≤ T i)
    (Γ : ∀ j, (p (Q.π j)).Series (T (Q.π j)) (x j)) :
    Computable Q (n := fun i => (p i).n) (μ := fun i => (p i).μ) (fun j => Elt.code (Γ j).law) (fun i => (p i).ℓ)
      fun j => (Γ j).φ := by
  unpack hp with hn gens mul inv maps
  refine ⟨Coded.of_computes hQ (.of_le hn hT fun i => (le i).1) mul inv hT hx (fun j => (Γ j).mul) fun j => (Γ j).inv,
    gens.un_length, ?_, ?_⟩
  · refine .of_le (gens.weaken.list_getD (PolyU.toPoly .var) (.const 0)) hT.weaken fun l => ?_
    exact (le_muBelow (μ := (p l.1).μ) l.2.2).trans ((Nat.le_add_left ..).trans (le l.1).2)
  · have level : Poly (Q.round fun i => (p i).ℓ).all fun l => l.2.1.n := PolyU.toPoly .var
    have query : Poly ((Q.round fun i => (p i).ℓ).on fun l => V ((p (Q.π l.1)).μ l.2.1.n))
        fun z => (x z.1.1, z.2.1) := hx.weaken.weaken.mk .var
    have program : Poly (Q.round fun i => (p i).ℓ).all fun l => (p (Q.π l.1)).φ.getD l.2.1.n (p (Q.π l.1)).mul :=
      (hQ.poly maps).weaken.list_getD level (hQ.poly mul).weaken
    refine .of_described program.weaken (hQ.poly hT).weaken.weaken query fun z => ?_
    have lt := z.1.2.2.trans_eq (Γ z.1.1).length.symm
    rw [List.getD_eq_getElem _ _ lt]
    exact ((Γ z.1.1).maps ⟨_, lt⟩).single z.2.1

end

/-- The parameters of a computable series are short. -/
private theorem SeriesPar.Series.leafCount_le {p : SeriesPar} {T : ℕ} {X : Type} [Enc X] {x : X} (Γ : p.Series T x) :
    leafCount p ≤ (T + 3) * (3 * T + 1) := by
  have number {n} (le : n ≤ T) : leafCount n ≤ 2 * T + 1 := leafCount_nat_le_of_lt (le.trans_lt Nat.lt_two_pow_self)
  have gens : leafCount p.gens ≤ p.ℓ * (2 * T + 1) + 1 := leafCount_le_mul fun m mem => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    refine number (le_trans ?_ ((Nat.le_add_left ..).trans Γ.le.2))
    simpa [μ, hj] using le_muBelow (μ := p.μ) hj
  have maps : leafCount p.φ ≤ p.ℓ * T + 1 := Γ.length ▸ leafCount_le_mul Γ.short.2.2
  have length (k : ℕ) : p.ℓ * k ≤ T * k := Nat.mul_le_mul_right _ ((Nat.le_add_right ..).trans Γ.le.2)
  change leafCount p.n + (leafCount p.gens + (leafCount p.mul + (leafCount p.inv + leafCount p.φ))) ≤ _
  linarith [number Γ.le.1, Γ.short.1, Γ.short.2.1, length (2 * T + 1), length T, Nat.zero_le T]

theorem pbd_series {ι : Type} {T : ι → ℕ} {p : ι → SeriesPar} {X : ι → Type} [∀ i, Enc (X i)] {x : ∀ i, X i}
    (Γ : ∀ i, (p i).Series (T i) (x i)) : PBd (Tape.bare T) fun i => leafCount (p i) :=
  ((PBd.sz.add (.const 3)).mul (((PBd.const 3).mul .sz).add (.const 1))).of_le fun i => (Γ i).leafCount_le

variable [Gates.Matrices 𝔤]

/-! ## Theorem 32.16 -/

/-- The number `𝖲` is computed. -/
private theorem poly_copies {Γ : Ctx} {p : Γ.ι → SeriesPar} {d : Γ.ι → ℕ} (hp : Poly Γ p) (hd : Poly Γ d)
    (hμ : PolyU (Γ.ext (fun _ => UnaryNumber) fun i l => l.n < (p i).ℓ) fun l => (p l.1).μ l.2.1.n) :
    Poly Γ fun i => copies (p i).ℓ (p i).μ (d i) :=
  have gens : Poly Γ fun i => (p i).gens := PolyT.hd (PolyT.tl hp)
  have len := gens.un_length
  (((PolyU.muBar hμ len).toPoly.nat_mul len.toPoly).nat_mul
    ((Poly.const 1).nat_add (PolyU.muBelow hμ len fun _ => le_rfl).toPoly)).nat_mul
    (((Poly.const 1).finset_Ico len).finset_prod_nat ((gens.weaken.list_getD .var (.const 0)).nat_add hd.weaken))

variable {𝒢 : GateSet} {table : BinaryTree} (words : 𝒢.Worded table) {first second : 𝒢.Gate → Prop}

variable (𝒢 first second) in
/-- Parameters, a bound `T` and a set of inputs that is not empty; the gates that the two circuits use. -/
derive_inputs Told of (StabilizerCircuit 𝒢 _ _) at IntLat.UniformList named small le wf inj
  adding (some : SieveData p T)
    (uses : (∀ g ∈ p.given.prepGates, first g.gate) ∧ ∀ g ∈ p.given.actGates, second g.gate)

private instance (i : Told 𝒢 first second) : Enc.Injective i.X :=
  ⟨fun a b e => Subtype.ext (i.inj a.2 b.2 (Enc.Injective.inj e))⟩

include words

private theorem short :
    PBd (Tape.bare fun i : Told 𝒢 first second => i.T) fun i =>
      leafCount (UnaryNumber.mk i.p.n, UnaryNumber.mk i.T, i.p) := by
  have circuits := Circuits.short words.leafCount_gate_le (Γ := Tape.bare fun i : Told 𝒢 first second => i.T)
    ((PBd.const 3).mul .sz)
    fun i => ⟨i.small.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ 2)), i.small.2⟩
  refine (((pbd_series fun i : Told 𝒢 first second => i.some.Γ).add circuits).add
    (((PBd.const 4).mul .sz).add (.const 5))).of_le fun i => ?_
  have case : leafCount i.p.central ≤ 2 := by cases i.p.central <;> decide
  have := leafCount_nat_le_of_lt (i.le.trans_lt Nat.lt_two_pow_self)
  change leafCount (UnaryNumber.mk i.p.n) +
    (leafCount (UnaryNumber.mk i.T) + (leafCount i.p.toSeriesPar + (leafCount i.p.central +
    (leafCount i.p.d + leafCount i.p.given)))) ≤ leafCount i.p.toSeriesPar + leafCount i.p.given + (4 * i.T + 5)
  size [i.some.Γ.le.1]

/-- One program writes the circuits; the gates of `Prep` may be sockets. -/
private theorem exists_writer [ex : Extra] [Extra.Had] (closed : Gates.Native second) [Sockets]
    [Extra.In (al := Sockets.allowed) 𝒢] (opened : Gates.Native (al := Sockets.allowed) first) : ∃ᵈ (s : Tape.Source)
      (C : ℕ),
      ∀ (p : SievePar 𝒢.Gate) T, p.given.Within T → p.d ≤ T → p.given.WF →
        ((∀ g ∈ p.given.prepGates, first g.gate) ∧ ∀ g ∈ p.given.actGates, second g.gate) →
        (∀ X : Set (SieveData p T), X.InjOn (·.x) → IntLat.UniformList 𝒢 s.det C p.n T p
          (copies p.ℓ p.μ p.d * (T + 2) ^ C) ((T + 2) ^ C) (muBelow p.μ p.ℓ) (fun x : X => x.1.trial)
          (𝒢.forward table)) ∧
        ∀ x : SieveData p T, x.trial.circuit.count prepName ≤ copies p.ℓ p.μ p.d ∧ ∃ K, x.trial.HasLaw K ∧
          FindsGenerators (Elt.code _) K x.H (muBelow p.μ p.ℓ)
            (1 / 16 + copies p.ℓ p.μ p.d * (x.ε₁ + stepError p.central p.d)) := by
  let Γ := Tape.shown (fun i : Told 𝒢 first second => (UnaryNumber.mk i.p.n, UnaryNumber.mk i.T, i.p)) (·.T)
  let Q := (QCtx.of Γ).reg fun i => i.X
  have all : Poly Γ fun i => (UnaryNumber.mk i.p.n, UnaryNumber.mk i.T, i.p) := ⟨.inp, (short words).via id .sz⟩
  unpack all with _ hT hp central hd given
  have fine : Q.Fine := (QCtx.Fine.of hT all.2).ext
    ((Circuits.reg_input given).of_leafCount_le fun _ x _ => ⟨x.1.x, trivial, le_rfl⟩)
  have hx : Poly Q.all fun j => j.2.1.1.x := Poly.var.of_enc fun _ => rfl
  have series := computable (Q := Q) fine.ok hp hT hx (fun i => i.some.Γ.le) fun j => j.2.1.1.Γ
  have pos (i : Told 𝒢 first second) : 1 ≤ i.p.d := i.some.case.pos
  obtain ⟨count, staged, output⟩ := sieve_circuit fine series central (.of_le hd hT (·.le)) pos
    (·.some.Γ.series.mu_pos) (Circuits.source fine series.coded.len given (·.wf) hx opened closed (·.uses)
      fun j => j.2.1.1.source)
    (fun j => j.2.1.1.Γ.series) fun j => j.2.1.1.case
  obtain ⟨s, C, uniform⟩ := IntLat.exists_uniformList_among words
    (R := fun (i : Told 𝒢 first second) (x : i.X) => x.1.trial)
    (fun i => (pos i).trans i.le) (short words) staged (poly_copies hp hd series.mu)
    (n := fun i => muBelow i.p.μ i.p.ℓ) (fun i => copies_pos i.some.Γ.series.pos (pos i))
    (.muBelow series.mu series.len fun _ => le_rfl) fun i x =>
      (output ⟨i, x, trivial⟩).imp fun _ => And.imp_right (·.length)
  refine ⟨s, C, fun p T small le wf uses => ?_⟩
  let alone (x : SieveData p T) : Q.all.ι :=
    ⟨⟨p, T, small, le, wf, {x}, Set.injOn_singleton .., x, uses⟩, ⟨x, rfl⟩, trivial⟩
  exact ⟨fun X inj => .of_input fun x => uniform ⟨p, T, small, le, wf, X, inj, x, uses⟩,
    fun x => ⟨count (alone x), output (alone x)⟩⟩

/-- Theorem 32.16: one program writes the circuits. -/
theorem stabilizer_circuit : ∃ᵈ (s : Tape.Source) (C : ℕ), StabilizerCircuit 𝒢 s.det C := by
  let := 𝒢.extra
  have := words.had
  obtain ⟨s, C, written⟩ := exists_writer words words.native words.native
  refine ⟨s, C, fun p T small le wf => ?_⟩
  obtain ⟨uniform, result⟩ := written p T small le wf ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  exact ⟨fun X inj => (uniform X inj).among (Set.subset_univ _), Placed.contain_le fun x => (result x).1, result⟩

omit words in
/-- The circuit of Theorem 32.16 is written without the inverse of `V`. -/
@[expose] def StabilizerOpenAt (𝒢 : GateSet) {l : ℕ} (V : unitaryGroup (BitVec l) ℂ) (P : Prog Empty Empty) (C : ℕ) :
    Prop :=
  ∀ (p : SievePar (𝒢.adjoin V).Gate) T, p.given.Open → p.given.Within T → p.d ≤ T → p.given.WF →
    (∀ X : Set (SieveData p T), X.InjOn (·.x) → IntLat.UniformList (𝒢.adjoin V) P C p.n T p
      (copies p.ℓ p.μ p.d * (T + 2) ^ C) ((T + 2) ^ C) (muBelow p.μ p.ℓ) (fun x : X => x.1.trial) (forwards 𝒢 V)) ∧
    ∀ x : SieveData p T, ∃ K, x.trial.HasLaw K ∧ FindsGenerators (Elt.code _) K x.H (muBelow p.μ p.ℓ)
      (1 / 16 + copies p.ℓ p.μ p.d * (x.ε₁ + stepError p.central p.d))

omit words in
theorem stabilizer_open {l : ℕ} {V : unitaryGroup (BitVec l) ℂ} (words : 𝒢.Boxed V table) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), StabilizerOpenAt 𝒢 V s.det C := by
  have closed := words.nativeOn_old
  have opened := words.nativeOn_open
  let := (𝒢.adjoin V).extra.without (enc (𝒢.boxInv V))
  let : Sockets := .without ..
  have := GateSet.in_without (𝒢 := 𝒢.adjoin V) (enc (𝒢.boxInv V))
  have := Extra.Had.ofMachine
  obtain ⟨s, C, written⟩ := exists_writer words.worded closed opened
  refine ⟨s, C, fun p T uses small le wf => ?_⟩
  obtain ⟨uniform, result⟩ := written p T small le wf ⟨uses.prep, uses.act⟩
  exact ⟨fun X inj => (uniform X inj).among (forward_subset words), fun x => (result x).2⟩

end Stab

end QL
