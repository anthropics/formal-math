/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Table.Machine.Size
import QL.Num.Nat.Size

/-! # A transition takes polynomial time -/

public section

namespace QL.ProgramTable

open Crypto

variable {Γ : Ctx} {T : Γ.ι → Table} {M n v : Γ.ι → ℕ} {s : Γ.ι → Config} {S : Γ.ι → Memory}

@[poly] theorem poly_cap (hM : Poly Γ M) (hM' : PBd Γ M) (hn : Poly Γ n) : PolyU Γ fun i => cap (M i) (n i) :=
  .of_bd (hn.nat_min hM) (hM'.of_le fun _ => min_le_right ..)

derive_poly get put Memory.areg Memory.setR Memory.setA Memory.write Memory.start

@[poly] theorem Memory.reg.poly (hS : Poly Γ S) (hv : Poly Γ v) : Poly Γ fun i => (S i).reg (v i) :=
  .bv_resize (by poly [Memory.reg]) (.const 64)

@[poly] theorem Memory.word.poly (hS : Poly Γ S) (hv : Poly Γ v) : Poly Γ fun i => (S i).word (v i) :=
  .bv_resize (by poly [Memory.word]) (.const 64)

@[poly] theorem poly_readWords (hS : Poly Γ S) (hv : Poly Γ v) (hn : PolyU Γ n) :
    Poly Γ fun i => readWords (S i).word (v i) (n i) := by
  exact .words_resize (by poly [readWords]) hn.bd fun _ => by simp [readWords]

@[poly] theorem poly_readBits (hS : Poly Γ S) (hv : Poly Γ v) (hn : PolyU Γ n) :
    Poly Γ fun i => readBits (S i).word (v i) (n i) := (poly_readWords hS hv hn.un_words).wordsBits hn

derive_poly Memory.block given unary n

derive_poly Active.next storeAt Config.S writeTo hop descend

/-- Both numbers have about `B` digits. -/
private abbrev Light (B : ℕ) (y : ℕ × ℕ) : Prop := y.1.size ≤ B + 1 ∧ y.2.size ≤ B + 1

private theorem light_hop {B : ℕ} {L : List Caller} (hL : leafCount L ≤ B) {y} (h : Light B y) : Light B (hop L y) := by
  simp only [hop]
  split
  · exact h
  next passed =>
  have port := leafCount_getD_le (l := (L.getD y.2 {}).ws) (n := y.1) (z := {}) fun e => passed (.inr (by rw [e]))
  have record := leafCount_getD_le (l := L) (n := y.2) (z := {}) fun e => passed (.inr (by rw [e]; rfl))
  have name := (Nat.size_le_size (Nat.sub_le ((L.getD y.2 {}).ws.getD y.1 {}).pass 1)).trans_lt (size_lt_leafCount _)
  have host := size_lt_leafCount (L.getD y.2 {}).host.l
  rw [Port.leafCount_eq] at port
  rw [Caller.leafCount_eq, Active.leafCount_eq] at record
  constructor <;> dsimp only <;> omega

private theorem light_descend {B : ℕ} {W : List Pane} (hW : leafCount W ≤ B) {y} (h : Light B y) :
    Light B (descend W y) := by
  simp only [descend]
  split
  · exact h
  next lent =>
  have pane := leafCount_getD_le (l := W) (n := y.1) (z := {}) fun e => lent (by rw [e])
  rw [Pane.leafCount_eq] at pane
  have numbers := And.intro (size_lt_leafCount (W.getD y.1 {}).g) (size_lt_leafCount (W.getD y.1 {}).h)
  split
  · next inBlock =>
    have place := size_lt_leafCount (W.getD y.1 {}).v
    have offset : y.2.size < leafCount (W.getD y.1 {}).b := (Nat.size_le_size inBlock.le).trans_lt (size_lt_leafCount _)
    exact ⟨by dsimp only; omega, (Nat.size_add_le ..).trans (by omega)⟩
  · exact ⟨by dsimp only; omega, (Nat.size_le_size (Nat.sub_le ..)).trans h.2⟩

/-- A walk along a list, from pair to pair of short numbers. -/
private theorem poly_walk {α : Type} [Enc α] {L : Γ.ι → List α} {f : List α → ℕ × ℕ → ℕ × ℕ}
    (light : ∀ {B L}, leafCount L ≤ B → ∀ {y}, Light B y → Light B (f L y))
    (hf : ∀ {Δ : Ctx} {L : Δ.ι → List α} {y}, Poly Δ L → Poly Δ y → Poly Δ fun i => f (L i) (y i))
    (hL : Poly Γ L) (hn : Poly Γ n) (hv : Poly Γ v) : Poly Γ fun i => (f (L i))^[(L i).length] (n i, v i) := by
  have all : Poly Γ fun i => (L i, n i, v i) := by poly
  have small : Small Γ (fun _ => ℕ × ℕ) fun i y => ∃ j ≤ (L i).length, Light (leafCount (L i, n i, v i)) y :=
    .of_le (((PBd.const 4).mul all.leafCount).add (.const 6)) fun i y ⟨_, _, first, second⟩ => by
      have digits := add_le_add (leafCount_le_of_size_le first) (leafCount_le_of_size_le second)
      exact digits.trans (by omega)
  refine .iterate_inv (fun i _ => Light (leafCount (L i, n i, v i))) hL.un_length (hn.mk hv) (fun i => ?_)
    (fun _ _ _ _ => light (Nat.le_add_right ..)) small (hf hL.weaken .var)
  have digits := And.intro (size_lt_leafCount (n i)) (size_lt_leafCount (v i))
  constructor <;> simp only [leafCount_pair] <;> omega

@[poly] theorem Config.way.poly (hs : Poly Γ s) (hn : Poly Γ n) : Poly Γ fun i => (s i).way (n i) :=
  poly_walk light_hop hop.poly (by poly) hn (by poly)

@[poly] theorem position.poly {W : Γ.ι → List Pane} (hW : Poly Γ W) (hv : Poly Γ v) (hn : Poly Γ n) :
    Poly Γ fun i => position (W i) (v i) (n i) := by
  have walk := poly_walk light_descend descend.poly hW hv hn
  poly [position]

derive_poly Config.port Config.advance
derive_poly Config.start Config.ins Config.Fin Config.pending Config.out Instruction.next Instruction.moves Config.need
derive_poly Port.read Config.fresh Config.qcall
derive_poly Instruction.act Config.back Config.call Config.enter step given bd M

@[poly] theorem poly_numQubits {g : Γ.ι → Gate} (hg : Poly Γ g) : Poly Γ fun i => (g i).numQubits := by
  have byCases (g : Gate) : g.numQubits = if g = .cnot then 2 else if g = .ccx then 3 else 1 := by cases g <;> rfl
  simp only [byCases]
  poly

derive_poly Config.win Instruction.action Config.action

theorem small_grown (hT : Poly Γ T) (hM' : PBd Γ M) (hn : PBd Γ n) (hs : Poly Γ s) :
    Small Γ (fun _ => Config) fun i x => ∃ j ≤ n i, Grown (T i) (M i) (s i) j x :=
  have growth : PBd Γ fun i => growth (leafCount (T i)) (65 * M i) :=
    (PBd.const 1000).mul (((hT.leafCount.add ((PBd.const 65).mul hM')).add (.const 1)).pow 2)
  .of_le (hs.leafCount.add (hn.mul growth)) fun i x ⟨j, hj, hx⟩ => hx.size.trans (by gcongr)

/-- The run without calls from the main program. -/
theorem poly_iterate (hT : Poly Γ T) (hM : Poly Γ M) (hM' : PBd Γ M) (hn : PolyU Γ n) (hs : Poly Γ s)
    (room : ∀ i, (s i).peak + n i * 128 ≤ M i) : Poly Γ fun i => (step (T i) (M i) (0, []))^[n i] (s i) :=
  Poly.iterate_inv (fun i => Grown (T i) (M i) (s i)) hn hs (fun _ => .refl)
    (fun i _ hj _ hx => hx.step hj (room i) zero_le zero_le) (small_grown hT hM' hn.bd hs) (by poly)

end QL.ProgramTable
