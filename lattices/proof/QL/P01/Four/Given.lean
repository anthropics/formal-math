/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.StabGiven
import QL.Quantum.Listing.Written.Counted
import QL.P01.Four.Groups.Theorems
import QL.P01.Adjoint.Decomposition.Staged
import QL.Data.Sizes.Rules
import QL.Quantum.Staged.Long.CTrial
import QL.P01.Stab.GivenPair
import QL.P01.Ball.Written
import QL.Poly.Tactic.Reuse.Unpack
import QL.Witness.Inputs

/-! # Theorem 37.13 for algorithms and circuits that are given as data -/

public section

namespace QL.Four

open Crypto Matrix Sieve F2 Stab Pair
open scoped Pointwise

variable {𝔤 : Type} [Gates 𝔤] [Gates.Matrices 𝔤]

namespace SecondData

variable {p : SecondPar 𝔤} {T : ℕ} (x : SecondData p T) (hκ : 7 ≤ p.κ)
include hκ

private theorem rows : Rows x.S x.L x.N x.Ω p.κ x.first x.second := ⟨x.pair, x.single, x.core, hκ⟩

private theorem strings_eq : Strings.of (Elt.code x.law) = .of (x.rows hκ).code :=
  x.strings.trans ((x.rows hκ).setup.strings_eq (x.rows hκ).adapted (x.rows hκ).len)

private theorem trial_eq [Sixteenth] : x.trial = stabilizer (Sixteenth.gate (gateBits p.c p.b p.d p.κ))
    (.of (x.rows hκ).code) (fun a : Fin (p.c + p.b) → ℕ => coordBits p.κ (fun _ => 2) _ fun t => a t) p.d p.κ
    (p.given.action x.x Bits.toBools) (p.given.prep x.x) := by
  rw [trial, x.strings_eq hκ]

/-- `Γ(2𝔯)` is the group of the strings. -/
private noncomputable def iso : GamTwo x.L x.N x.Ω p.κ ≃* Elt x.law :=
  .mk ((x.rows hκ).code.trans (Elt.code x.law).symm) fun g g' => (Equiv.symm_apply_eq _).2 <| by
    simpa [Strings.of] using (congrFun₂ (congrArg Strings.mul (x.strings_eq hκ)) ((x.rows hκ).code g)
      ((x.rows hκ).code g')).symm

private theorem comap_H : x.H.comap (x.iso hκ).toMonoidHom = (x.rows hκ).H := by
  have h := x.rows hκ
  have := x.pair.latL
  rw [Rows.H, gamH, ← h.setup.range_barHom]
  ext g
  refine (x.image _).trans ⟨?_, ?_⟩
  · rintro ⟨a, retains, same⟩
    obtain ⟨a, ha, rfl⟩ := (retains_iff x.pair.posDef).1 retains
    exact ⟨⟨a, ha⟩, h.code.injective ((h.setup.code_of h.adapted h.len ha.2).trans same.symm)⟩
  · rintro ⟨a, same⟩
    exact ⟨a.1.1, (retains_iff x.pair.posDef).2 ⟨a.1, a.2, rfl⟩, same ▸ h.setup.code_of h.adapted h.len a.2.2⟩

private theorem source_rows : p.given.Source x.x (fun g => Bits.toBools ((x.rows hκ).code g))
    (x.U.comp (x.iso hκ).toMonoidHom) (x.rows hκ).H x.ε₁ :=
  ⟨fun g => x.source.acts (x.iso hκ g), x.source.near.imp fun _ h => ⟨x.comap_H hκ ▸ h.1.comp _, h.2⟩⟩

private theorem finds {K len err} (h : FindsGenerators (x.rows hκ).code K (x.rows hκ).H len err) :
    FindsGenerators (Elt.code x.law) K x.H len err := by
  refine ⟨h.length, h.pr.trans (PMF.pr_mono _ ?_)⟩
  rintro L ⟨inside, spans⟩
  refine ⟨fun a ha => ?_, ?_⟩
  · exact congrArg (Elt.code x.law).symm ((x.rows hκ).code.apply_symm_apply a) ▸ (x.comap_H hκ).ge (inside a ha)
  · rw [← Subgroup.map_comap_eq_self_of_surjective (f := (x.iso hκ).toMonoidHom) (x.iso hκ).surjective x.H,
      x.comap_H hκ, ← spans, MonoidHom.map_closure]
    exact congrArg _ (Set.image_preimage_eq _ (x.iso hκ).surjective).symm

end SecondData

private derive_poly sz₂ [muBar₂, hh, wW, n₀] given unary c, unary b, unary d, unary κ

variable {𝒢 : GateSet} {table : BinaryTree} (words : 𝒢.Worded table) {first second : 𝒢.Gate → Prop}

variable (𝒢 first second) in
/-- The binders of `StabilizerCircuit` as a structure: the parameters `p`, the bound `T` with the hypotheses `small` to
`wf` in their order, and a set `X` of inputs on which `x ↦ x.x` is injective (`inj`); moreover some input,
and the gates that the two circuits use. -/
derive_inputs Told of (StabilizerCircuit 𝒢 _ _) at IntLat.UniformList named small seven_le series pos le wf inj
  adding (some : SecondData p T)
    (uses : (∀ g ∈ p.given.prepGates, first g.gate) ∧ ∀ g ∈ p.given.actGates, second g.gate)

private instance (i : Told 𝒢 first second) : Enc.Injective i.X :=
  ⟨fun a b e => Subtype.ext (i.inj a.2 b.2 (Enc.Injective.inj e))⟩

private theorem Told.bounds (i : Told 𝒢 first second) : i.p.n ≤ i.T ∧ i.p.κ ≤ i.T + 1 ∧ i.p.c + i.p.b ≤ i.T := by
  have series := i.series
  obtain ⟨k, hk⟩ : ∃ k, i.p.κ = k + 2 := ⟨i.p.κ - 2, by have := i.seven_le; omega⟩
  simp only [SecondPar.n, hk, Nat.add_one_sub_one, add_mul, mul_add, one_mul, mul_one] at series ⊢
  omega

include words

private theorem short :
    PBd (Tape.bare fun i : Told 𝒢 first second => i.T) fun i =>
      leafCount (UnaryNumber.mk i.p.n, UnaryNumber.mk i.T, i.p) := by
  have circuits := Circuits.short words.leafCount_gate_le (Γ := Tape.bare fun i : Told 𝒢 first second => i.T)
    ((PBd.const 3).mul .sz)
    fun i => ⟨i.small.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ 2)), i.small.2⟩
  refine (circuits.add (((PBd.const 12).mul .sz).add (.const 14))).of_le fun i => ?_
  have number {n} (le : n ≤ i.T + 1) : leafCount n ≤ 2 * (i.T + 1) + 1 :=
    leafCount_nat_le_of_lt (le.trans_lt Nat.lt_two_pow_self)
  obtain ⟨length, level, rank⟩ := i.bounds
  change leafCount (UnaryNumber.mk i.p.n) +
    (leafCount (UnaryNumber.mk i.T) + (leafCount i.p.c + (leafCount i.p.b + (leafCount i.p.κ + (leafCount i.p.d +
    (leafCount i.p.mul + (leafCount i.p.inv + leafCount i.p.given))))))) ≤ leafCount i.p.given + (12 * i.T + 14)
  rw [leafCount_un_mk, leafCount_un_mk]
  linarith [number (n := i.p.c) (by omega), number (n := i.p.b) (by omega), number level,
    number (i.le.trans i.T.le_succ), i.some.short.1, i.some.short.2]

/-- One program writes the circuits, whatever stands for the gate of order `16`; the gates of `Prep` may be sockets. -/
private theorem exists_writer [ex : Extra] [Extra.Had] [Sixteenth] [Sixteenth.Ok] (closed : Gates.Native second)
    [Sockets] [Extra.In (al := Sockets.allowed) 𝒢] (opened : Gates.Native (al := Sockets.allowed) first) : ∃ᵈ
      (s : Tape.Source) (C : ℕ),
      ∀ (p : SecondPar 𝒢.Gate) T, p.given.Within T → 7 ≤ p.κ → (p.κ - 1) * (1 + (p.c + p.b)) ≤ T → 1 ≤ p.d → p.d ≤ T →
        p.given.WF → ((∀ g ∈ p.given.prepGates, first g.gate) ∧ ∀ g ∈ p.given.actGates, second g.gate) →
        (∀ X : Set (SecondData p T), X.InjOn (·.x) → IntLat.UniformList 𝒢 s.det C p.n T p
          (sz₂ p.c p.b p.d p.κ * (T + 2) ^ C) ((T + 2) ^ C) ((p.κ - 1) * (p.c + p.b)) (fun x : X => x.1.trial)
          (𝒢.forward table)) ∧
        ∀ x : SecondData p T, x.trial.circuit.count prepName ≤ sz₂ p.c p.b p.d p.κ ∧ ∃ K, x.trial.HasLaw K ∧
          FindsGenerators (Elt.code _) K x.H ((p.κ - 1) * (p.c + p.b))
            (1 / 16 + sz₂ p.c p.b p.d p.κ * (x.ε₁ + 4 * 2 ^ (-(p.d : ℝ) / 2))) := by
  let Γ := Tape.shown (fun i : Told 𝒢 first second => (UnaryNumber.mk i.p.n, UnaryNumber.mk i.T, i.p)) (·.T)
  let Q := (QCtx.of Γ).reg fun i => i.X
  have all : Poly Γ fun i => (UnaryNumber.mk i.p.n, UnaryNumber.mk i.T, i.p) := ⟨.inp, (short words).via id .sz⟩
  unpack all with hn hT hc hb hκ hd mul inv given
  replace hc : PolyU Γ (·.p.c) := .of_le hc hT fun i => (Nat.le_add_right ..).trans i.bounds.2.2
  replace hb : PolyU Γ (·.p.b) := .of_le hb hT fun i => (Nat.le_add_left ..).trans i.bounds.2.2
  replace hκ : PolyU Γ (·.p.κ) := .of_le hκ hT.un_succ (·.bounds.2.1)
  replace hd : PolyU Γ (·.p.d) := .of_le hd hT (·.le)
  have fine : Q.Fine := (QCtx.Fine.of hT all.2).ext
    ((Circuits.reg_input given).of_leafCount_le fun _ x _ => ⟨x.1.x, trivial, le_rfl⟩)
  have hx : Poly Q.all fun j => j.2.1.1.x := Poly.var.of_enc fun _ => rfl
  have strings := Coded.of_computes (Q := Q) (n := fun i => i.p.n) fine.ok hn mul inv hT hx (fun j => j.2.1.1.mul)
    fun j => j.2.1.1.inv
  have coded : Stab.Coded Q (n := fun i => i.p.n) fun j => (j.2.1.1.rows j.1.seven_le).code :=
    (congrArg (Strings.Fast Q) (funext fun j => j.2.1.1.strings_eq j.1.seven_le)).mp strings
  have source := Circuits.source (Q := Q) (n := fun i => i.p.n) fine coded.len given (·.wf) hx opened closed
    (·.uses) fun j => j.2.1.1.source_rows j.1.seven_le
  obtain ⟨count, staged, output⟩ := sieve₂ (Q := Q) (c := (·.p.c)) (b := (·.p.b)) (d := (·.p.d)) (κ := (·.p.κ))
    (fun j => j.2.1.1.rows j.1.seven_le) hc hb hd hκ coded fine (fun i => ⟨i.seven_le, i.pos⟩)
    (fun i => ⟨i.some.core.one_le_c, i.some.core.one_le_b⟩) source
  have result (i : Told 𝒢 first second) (x : i.X) : x.1.trial.circuit.count prepName ≤ sz₂ i.p.c i.p.b i.p.d i.p.κ ∧
      ∃ K, x.1.trial.HasLaw K ∧ FindsGenerators (Elt.code _) K x.1.H ((i.p.κ - 1) * (i.p.c + i.p.b))
        (1 / 16 + sz₂ i.p.c i.p.b i.p.d i.p.κ * (x.1.ε₁ + 4 * 2 ^ (-(i.p.d : ℝ) / 2))) := by
    obtain ⟨-, K, law, found⟩ := output ⟨i, x, trivial⟩
    rw [x.1.trial_eq i.seven_le]
    exact ⟨(count ⟨i, x, trivial⟩).2, K, law, x.1.finds i.seven_le found⟩
  have pos (i : Told 𝒢 first second) : 0 < sz₂ i.p.c i.p.b i.p.d i.p.κ := by
    have := i.some.core.one_le_c
    have := i.seven_le
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.add_pos_left (by omega) _) (by omega)) (by omega)) (hh_pos i.pos)
  obtain ⟨s, C, uniform⟩ := IntLat.exists_uniformList_among words
    (R := fun (i : Told 𝒢 first second) (x : i.X) => x.1.trial)
    (fun i => i.pos.trans i.le) (short words) (staged.congr fun j => (j.2.1.1.trial_eq j.1.seven_le).symm)
    (sz₂.poly hc hb hd hκ) pos (n := fun i => (i.p.κ - 1) * (i.p.c + i.p.b)) (by poly)
    fun i x => (result i x).2.imp fun _ => And.imp_right (·.length)
  refine ⟨s, C, fun p T small seven series one le wf uses => ⟨fun X inj => .of_input fun x =>
    uniform ⟨p, T, small, seven, series, one, le, wf, X, inj, x, uses⟩, fun x => ?_⟩⟩
  exact result ⟨p, T, small, seven, series, one, le, wf, {x}, Set.injOn_singleton .., x, uses⟩ ⟨x, rfl⟩

private theorem exists_closed [Sixteenth] (ok : @Sixteenth.Ok 𝒢.extra _) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), StabilizerCircuit 𝒢 s.det C := by
  let := 𝒢.extra
  have := words.had
  obtain ⟨s, C, written⟩ := exists_writer words words.native words.native
  refine ⟨s, C, fun p T small seven series one le wf => ?_⟩
  obtain ⟨uniform, result⟩ := written p T small seven series one le wf ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  exact ⟨fun X inj => (uniform X inj).among (Set.subset_univ _), Placed.contain_le fun x => (result x).1, result⟩

/-- Theorem 37.13, with the gate of order `16`. -/
theorem stabilizer_circuit : ∃ᵈ (s : Tape.Source) (C : ℕ), @StabilizerCircuit _ .printed 𝒢 s.det C :=
  let := 𝒢.extra
  @exists_closed _ _ words .printed (Sixteenth.ok_printed words.isPhase16)

/-- The paragraph after the proof of Theorem 37.13: phase shifts in place of this gate. -/
theorem shifts_circuit : ∃ᵈ (s : Tape.Source) (C : ℕ), @StabilizerCircuit _ .compiled 𝒢 s.det C :=
  exists_closed words inferInstance

omit words in
/-- The circuit of Theorem 37.13 is written without the inverse of `V`. -/
@[expose] def StabilizerOpenAt [Sixteenth] (𝒢 : GateSet) {l : ℕ} (V : unitaryGroup (BitVec l) ℂ)
    (P : Prog Empty Empty) (C : ℕ) : Prop :=
  ∀ (p : SecondPar (𝒢.adjoin V).Gate) T, p.given.Open → p.given.Within T → 7 ≤ p.κ →
    (p.κ - 1) * (1 + (p.c + p.b)) ≤ T → 1 ≤ p.d → p.d ≤ T → p.given.WF →
    (∀ X : Set (SecondData p T), X.InjOn (·.x) → IntLat.UniformList (𝒢.adjoin V) P C p.n T p
      (sz₂ p.c p.b p.d p.κ * (T + 2) ^ C) ((T + 2) ^ C) ((p.κ - 1) * (p.c + p.b)) (fun x : X => x.1.trial)
      (forwards 𝒢 V)) ∧
    ∀ x : SecondData p T, ∃ K, x.trial.HasLaw K ∧ FindsGenerators (Elt.code _) K x.H ((p.κ - 1) * (p.c + p.b))
      (1 / 16 + sz₂ p.c p.b p.d p.κ * (x.ε₁ + 4 * 2 ^ (-(p.d : ℝ) / 2)))

omit words in
/-- With phase shifts for the gate of order `16`. -/
theorem stabilizer_open {l : ℕ} {V : unitaryGroup (BitVec l) ℂ} (words : 𝒢.Boxed V table) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), StabilizerOpenAt 𝒢 V s.det C := by
  have closed := words.nativeOn_old
  have opened := words.nativeOn_open
  let := (𝒢.adjoin V).extra.without (enc (𝒢.boxInv V))
  let : Sockets := .without ..
  have := GateSet.in_without (𝒢 := 𝒢.adjoin V) (enc (𝒢.boxInv V))
  have := Extra.Had.ofMachine
  obtain ⟨s, C, written⟩ := exists_writer words.worded closed opened
  refine ⟨s, C, fun p T uses small seven series one le wf => ?_⟩
  obtain ⟨uniform, result⟩ := written p T small seven series one le wf ⟨uses.prep, uses.act⟩
  exact ⟨fun X inj => (uniform X inj).among (forward_subset words), fun x => (result x).2⟩

end QL.Four
