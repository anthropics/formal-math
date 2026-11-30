/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Circuits.Sieve
import QL.P01.Stab.GivenPair
import QL.Quantum.Texts.Close.Near
import QL.Machine.Table.Sim.Tree
import QL.P01.Written.Permuting
import QL.P01.Four.Groups.Theorems
import QL.P01.Adjoint.Decomposition.Staged
import Batteries.Data.BitVec.Lemmas
import QL.P01.Four.Groups.Core

/-! # Consistency: the situations of Proposition 32.15 and of Theorems 32.16 and 37.13 occur -/

public section

namespace QL.Stab

open Matrix Sieve F2 Filter Function

/-! ## Programs -/

/-- A function on finitely many inputs is looked up in a table. -/
private theorem poly_of_finite {ι : Type} [Finite ι] {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]
    {x : ∀ i, α i} (inj : Injective fun i => enc (x i)) (f : ∀ i, β i) : Poly (.given x) f := by
  have := Fintype.ofFinite ι
  let table := Function.extend (fun i => enc (x i)) (fun i => enc (f i)) fun _ => BinaryTree.nil
  let rows := (Finset.univ.toList.map fun i => enc (x i)).map fun v => (v, table v)
  have input : Poly (.given x) fun i => enc (x i) := Poly.given.of_enc fun _ => rfl
  refine ((input.list_lookup (.const rows)).option_getD (.const .nil)).of_enc fun i => ?_
  rw [List.lookup_graph _ (by simp), Option.getD_some, enc_val]
  exact inj.extend_apply ..

/-- A function on finitely many inputs has a description. -/
private theorem exists_computes {ι : Type} [Finite ι] {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]
    [∀ i, Enc.Injective (β i)] {x : ∀ i, α i} (inj : Injective fun i => enc (x i)) (f : ∀ i, β i) :
    ∃ d, ∀ᶠ T in atTop, Computes d T x f := by
  obtain ⟨s, C, run⟩ := (NearLng.self.poly (poly_of_finite inj f)).exists_dtime
  obtain ⟨N, time⟩ : ∃ N : ι → ℕ, ∀ i, DeterministicTime s.det (x i) (N i) (· = f i) := ⟨_, run⟩
  refine ⟨ProgramTable.table nofun s.det, (eventually_all.2 fun i => eventually_ge_atTop (N i)).mono fun T le => ?_⟩
  exact ⟨_, T, ProgramTable.at_table ..,
    fun i => (time i).mono (Nat.cast_le.2 (le i)) (Nat.cast_le.2 (le i)) fun _ => id⟩

/-! ## Permutations of a register -/

variable {G : Type} [Gates G]

private theorem eventually_within {n : ℕ} (D : Circuits n G) : ∀ᶠ T in atTop, D.Within T :=
  (eventually_ge_atTop (D.prepCircuit.size + D.actCircuit.size)).mono fun _ _ => ⟨by omega, by omega⟩

variable [Gates.Matrices G]

/-- A permutation of a register, chosen by the input register, is carried out by gates of `𝒢`. -/
private theorem exists_gates {𝒢 : GateSet} (h : 𝒢.Elementary) {a m : ℕ}
    (π : (Fin a → Bool) → Equiv.Perm (Fin m → Bool)) :
    ∃ (w : ℕ) (gates : List (Placed (a + m + w) 𝒢.Gate)), let C : Common.QuantumCircuit 𝒢.Gate :=
      ⟨a, m, w, gates.map .inl⟩
      C.WellFormed ∧ ∀ x y z y', C.block x (y, z) (y', fun _ => false) =
        if z = fun _ => false then Crypto.funMatrix (π x) y y' else 0 := by
  obtain ⟨table, words⟩ := h.exists_worded
  have input : Poly (.of Unit) fun u => enc u := Poly.self.enc
  have table (f : (Fin a → Bool) × (Fin m → Bool) → Fin m → Bool) : Poly (.of _) f :=
    poly_of_finite (x := fun p => p) Enc.Injective.inj f
  obtain ⟨w, gates, -, acts⟩ := exists_permuting (Γ := .of Unit) (.of input.un_leafCount input.leafCount) input
    (.const (UnaryNumber.mk a)) (.const (UnaryNumber.mk m)) (fun _ => injective_id) words (π := fun _ => π)
    (fun _ control register => (table fun p => π p.1 p.2).call (control.mk register))
    fun _ control register => (table fun p => (π p.1).symm p.2).call (control.mk register)
  exact ⟨w (), gates (), acts ()⟩

/-! ## Groups of strings -/

private instance {n : ℕ} (law : Group (V n)) : Finite (Elt law) := inferInstanceAs (Finite (V n))

private instance {n : ℕ} (law : Group (V n)) : Enc.Injective (Elt law) := inferInstanceAs (Enc.Injective (V n))

/-- A circuit without gates. -/
private theorem idle {m : ℕ} (x) : ((⟨0, m, 0, []⟩ : Common.QuantumCircuit G).staged x).mat = 1 := by
  ext p q
  simp only [Common.QuantumCircuit.mat_staged, Common.QuantumCircuit.block, Common.QuantumCircuit.gates,
    List.filterMap_nil, circuitOperator, of_apply, one_apply]
  refine if_congr ⟨fun same => Prod.ext (funext fun i : Fin m => ?_) (Subsingleton.elim (α := Fin 0 → Bool) ..),
    fun same => same ▸ rfl⟩ rfl rfl
  simpa [Common.QuantumCircuit.join, BitVec.getElem_ofFnLE] using congrArg (·.getLsbD i) same

/-- The group acts on its strings by multiplication, and `|0⟩` hides the trivial subgroup. -/
private theorem exists_source {𝒢 : GateSet} (h : 𝒢.Elementary) {n : ℕ} (law : Group (V n)) :
    ∃ (w : ℕ) (gates : _), let D : Circuits n 𝒢.Gate := ⟨0, n, w, [], gates⟩
    D.WF ∧ ∃ U, D.Source default (fun g => Bits.toBools (Elt.code law g)) U ⊥ 0 := by
  let bits : Elt law ≃ (Fin n → Bool) := (Elt.code law).trans (Bits.equivBools n)
  let times (g : Elt law) := bits.permCongr (.mulLeft g)
  obtain ⟨w, gates, wf, acts⟩ := exists_gates h fun u : Fin (0 + n) → Bool => times (bits.symm (u ∘ Fin.natAdd 0))
  let U : Representation (Elt law) (Fin n → Bool) :=
    { act g := Crypto.funMatrix (times g)
      act_one := (congrArg _ (funext fun _ => by simp [times])).trans Crypto.funMatrix_id
      act_mul g g' := (congrArg _ (funext fun _ => by simp [times])).trans (Crypto.funMatrix_mul ..).symm
      unitary g := Crypto.funMatrix_isometry (times g).injective }
  refine ⟨w, gates, ⟨⟨nofun, .nil⟩, wf⟩, U, fun g y z y' => ?_, Pi.single (fun _ => false) 1,
    ⟨fun g hg => ?_, fun g hg => ?_⟩, ?_⟩
  · have read : Fin.append (default : Fin 0 → Bool) (bits g) ∘ Fin.natAdd 0 = bits g := funext (Fin.append_right _ _)
    have action := acts (Fin.append (default : Fin 0 → Bool) (bits g)) y z y'
    rw [read, bits.symm_apply_apply] at action
    exact (congrFun₂ (Common.QuantumCircuit.mat_staged (G := 𝒢.Gate) _) ..).trans action
  · simp [Subgroup.mem_bot.1 hg, U.act_one, Ket.braket]
  · have moved y : y ≠ times g y := fun same => hg (by simpa [times] using congrArg bits.symm same)
    simp [U, Ket.braket, Crypto.funMatrix_apply, moved]
  · have idle x : (Circuits.prepCircuit ⟨0, n, w, [], gates⟩ |>.staged x).mat = 1 := idle x
    simp [stateDistance, stateNorm, Circuits.prepare, idle, Crypto.funMatrix_apply, Common.QuantumCircuit.clear,
      Pi.single_apply]

/-- Products and inverses have descriptions. -/
private theorem exists_law {n : ℕ} (law : Group (V n)) (x : Fin 0 → Bool) : ∃ mul inv, ∀ᶠ T in atTop,
    Computes mul T (fun a : Elt law × Elt law => (x, a)) (fun a => a.1 * a.2) ∧
      Computes inv T (fun a : Elt law => (x, a)) fun a => a⁻¹ :=
  have ⟨mul, products⟩ := exists_computes (fun _ _ same => congrArg Prod.snd (Enc.Injective.inj same)) _
  have ⟨inv, inverses⟩ := exists_computes (fun _ _ same => congrArg Prod.snd (Enc.Injective.inj same)) _
  ⟨mul, inv, products.and inverses⟩

/-! ## The group `𝔽₂` -/

/-- `𝔽₂`, written multiplicatively. -/
@[reducible] private def law : Group (V 1) := inferInstanceAs (Group (Multiplicative (V 1)))

/-- The series `𝔽₂ ⊇ 1` is computable. -/
private theorem exists_series (x : Fin 0 → Bool) : ∃ mul inv φ, ∀ᶠ T in atTop,
    ∃ Γ : SeriesPar.Series ⟨1, [1], mul, inv, φ⟩ T x, Γ.law = law := by
  let φ : ∀ j, V ([1].getD j 0) → Elt law | 0 => id | _ + 1 => 1
  obtain ⟨mul, inv, computed⟩ := exists_law law x
  obtain ⟨maps, mapped⟩ := exists_computes (x := fun z : V 1 => (x, z))
    (fun _ _ same => congrArg Prod.snd (Enc.Injective.inj same)) (φ 0)
  refine ⟨mul, inv, [maps], ?_⟩
  filter_upwards [computed, mapped, eventually_ge_atTop 2,
    eventually_ge_atTop (leafCount mul + leafCount inv + leafCount maps)]
    with T ⟨products, inverses⟩ mapped two short
  let S : ℕ → Subgroup (Elt law) | 0 => ⊤ | _ + 1 => ⊥
  have layer : IsLayer (S 0) (S 1) (φ 0) :=
    ⟨Subgroup.normal_top, Subgroup.normal_bot, bot_le, fun _ => trivial, fun _ _ => inv_mul_cancel _,
      fun a _ => ⟨a, inv_mul_cancel _⟩⟩
  have series : IsSeries 1 ([1].getD · 0) S φ := ⟨le_rfl, fun | 0, _ => le_rfl, rfl, rfl, fun | 0, _ => layer⟩
  exact ⟨⟨law, S, φ, series, ⟨one_le_two.trans two, two⟩, rfl, by simp; omega, products, inverses,
    fun | ⟨0, _⟩ => mapped⟩, rfl⟩

/-- Theorem 32.16: `|0⟩` hides the trivial subgroup. -/
theorem exists_sieveData {𝒢 : GateSet} (h : 𝒢.Elementary) : ∃ (p : SievePar 𝒢.Gate) (T : ℕ),
    p.given.Within T ∧ p.d ≤ T ∧ p.given.WF ∧ ∃ x : SieveData p T, p.n = 1 ∧ x.H = ⊥ ∧ x.ε₁ = 0 := by
  obtain ⟨mul, inv, φ, series⟩ := exists_series default
  obtain ⟨w, gates, wf, U, source⟩ := exists_source h law
  let p : SievePar 𝒢.Gate := ⟨⟨1, [1], mul, inv, φ⟩, false, 1, 0, 1, w, [], gates⟩
  obtain ⟨T, ⟨⟨_, S, _, series, le, _, _, _, _, _⟩, rfl⟩, long, pos⟩ :=
    (series.and ((eventually_within p.given).and (eventually_ge_atTop 1))).exists
  have general : Case false 1 1 S := ⟨le_rfl, by simp, by simp⟩
  exact ⟨p, T, long, pos, wf,
    ⟨default, ⟨law, S, _, series, le, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩, general, U, ⊥, 0, source⟩, rfl, rfl, rfl⟩

/-- Proposition 32.15: `|0⟩` in the group register hides the trivial subgroup, for any number `w` of other qubits. -/
theorem exists_findData : ∃ (p : FindPar) (T : ℕ), p.a ≤ T ∧ ∀ w, ∃ 𝒰 : Common.Several p.a p.n G,
    𝒰.w = w ∧ (∀ j, (𝒰.circuit j).WellFormed) ∧ ∃ x : FindData 𝒰 T, p.n = 1 ∧ x.H = ⊥ ∧ x.δ = 0 := by
  obtain ⟨mul, inv, φ, series⟩ := exists_series default
  let p : FindPar := ⟨⟨1, [1], mul, inv, φ⟩, 0⟩
  obtain ⟨T, Γ, -⟩ := series.exists
  refine ⟨p, T, T.zero_le, fun w => ?_⟩
  let 𝒰 : Common.Several p.a p.n G := ⟨w, fun _ => []⟩
  let Δ := (regular (Elt.code Γ.law)).beside (BitVec w)
  refine ⟨𝒰, rfl, fun _ => ⟨by simp [𝒰], .nil⟩,
    ⟨default, Γ, ⊥, 0, Δ, fun g => ((Action.Is.regular _).beside g).symm, fun j hj => ?_⟩, rfl, rfl, rfl⟩
  obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
  rw [show Γ.S (0 + 1) = ⊥ from Γ.series.bot, bot_sup_eq]
  refine ⟨Pi.single (0, 0) 1, ⟨fun g hg => ?_, fun g hg => ?_⟩, ?_⟩
  · simp [Subgroup.mem_bot.1 hg, Δ.act_one, Ket.braket]
  · simpa [Δ, Ket.braket, Representation.beside, regular, Crypto.funMatrix_apply, ← Equiv.symm_apply_eq] using hg
  · have idle x : ((𝒰.circuit 0).socket.circuit x).mat = (1 : Matrix (_ × BitVec w) (_ × BitVec w) ℂ) := by
      ext (p : _ × BitVec w) (q : _ × BitVec w)
      change (if (𝒰.circuit 0).join (.ofFn x) (.ofFn p.1) p.2 = (𝒰.circuit 0).join (.ofFn x) (.ofFn q.1) q.2 then 1
        else 0) = if p = q then 1 else 0
      exact if_congr (Common.QuantumCircuit.join_injective x).eq_iff rfl rfl
    have zero : Bits.ofBools (fun _ : Fin p.n => false) = 0 := rfl
    simp [stateDistance, stateNorm, FindPar.prep, idle, Crypto.funMatrix_apply, Pi.single_apply, zero]

/-! ## The group `Γ(2𝔯)` of the pair `2ℤ² ⊆ ℤ²` -/

open Pair Four
open scoped Pointwise

/-- The ring of the pair `2ℤ² ⊆ ℤ²`. -/
private abbrev evenRing : Submodule ℤ (Matrix (Fin 2) (Fin 2) ℚ) := rr (integerVectors _) ((2 : ℤ) • integerVectors _)
    []

private theorem evenPair : IsPair 1 ((2 : ℤ) • ℤ^2) (integerVectors _) :=
  ⟨.one, isLattice_two_smul inferInstance, inferInstance, Submodule.smul_le_self_of_tower .., inferInstance⟩

/-- Products are even, so `𝔠̃ = 𝔯`. -/
private theorem exists_core : ∃ (x : Fin 3 → _) (x' : Fin 1 → _), IsCore evenRing x x' := by
  have := evenPair.latN
  have even {X Y} (hX : X ∈ evenRing) (hY : Y ∈ evenRing) : X * Y ∈ (2 : ℤ) • evenRing := by
    refine ⟨(2⁻¹ : ℚ) • (X * Y), ⟨fun y hy => ?_, nofun⟩, by ext; simp⟩
    obtain ⟨z, hz, half⟩ := hY.1 y hy
    convert hX.1 z hz using 1
    simp [smul_mulVec, ← mulVec_mulVec, ← half, mulVec_smul, ← Int.cast_smul_eq_zsmul ℚ]
  have all : ctilde evenRing = evenRing :=
    le_antisymm (fun _ h => h.1) fun _ h => ⟨h, fun _ h' => ⟨even h h', even h' h⟩⟩
  exact exists_isCore evenPair.fg_rr (rr_mul_rr evenPair.le) le_rfl (by omega)
    ((congrArg (fun r : Submodule ℤ _ => Module.finrank ℤ r) rr_nil).trans finrank_nn)
    (by rw [all]; simp [dimTwo])

/-- An isometry of `ℤ²` that is `1` modulo `4` is `1`. -/
private theorem eq_one_of_retains {h} (retains : Retains 1 ℤ^2 [] ((2 : ℤ) • evenRing) h) :
    h = 1 := by
  obtain ⟨iso, -, X, hX, eq⟩ := retains
  refine Pair.minkowski (L := integerVectors _) .one iso.form fun y hy => ?_
  obtain ⟨z, hz, half⟩ := hX.1 y hy
  refine ⟨z, hz, ?_⟩
  change (4 : ℤ) • z = _
  rw [← eq, DistribSMul.toLinearMap_apply, smul_mulVec, ← half, DistribSMul.toLinearMap_apply, smul_smul]
  rfl

/-- Theorem 37.13: for the pair `2ℤ² ⊆ ℤ²` the group `H` is trivial, and `|0⟩` hides it with respect to the regular
representation. -/
theorem _root_.QL.Four.exists_secondData {𝒢 : GateSet} (h : 𝒢.Elementary) : ∃ (p : SecondPar 𝒢.Gate) (T : ℕ),
    p.given.Within T ∧ 7 ≤ p.κ ∧ (p.κ - 1) * (1 + (p.c + p.b)) ≤ T ∧ 1 ≤ p.d ∧ p.d ≤ T ∧ p.given.WF ∧
      ∃ x : SecondData p T, x.H = ⊥ ∧ x.ε₁ = 0 := by
  obtain ⟨x, x', core⟩ := exists_core
  have rows : Rows 1 (integerVectors _) ((2 : ℤ) • integerVectors _) [] 7 x x' := ⟨evenPair, nofun, core, le_rfl⟩
  let strs : Group (V (7 * (3 + 1) - (3 + 1))) := rows.code.symm.group
  have strings : Strings.of (Elt.code strs) = strings 7 (Fin.append x x') (fun _ => 2) _ :=
    (rows.setup.strings_eq rows.adapted rows.len).symm
  obtain ⟨w, gates, wf, U, source⟩ := exists_source h strs
  obtain ⟨mul, inv, computed⟩ := exists_law strs default
  let p : SecondPar 𝒢.Gate := ⟨3, 1, 7, 1, mul, inv, 0, _, w, [], gates⟩
  obtain ⟨T, ⟨products, inverses⟩, long, series, short⟩ := (computed.and ((eventually_within p.given).and
    ((eventually_ge_atTop 30).and (eventually_ge_atTop (leafCount mul + leafCount inv))))).exists
  have one : Elt.code strs 1 = toBits 7 (Fin.append x x') (fun _ => 2) _ 0 := congrArg Strings.one strings
  refine ⟨p, T, long, le_rfl, series, le_rfl, le_trans (show 1 ≤ 30 by decide) series, wf,
    ⟨default, 2, 1, _, _, [], x, x', evenPair, nofun, core, strs, strings,
      ⟨le_of_add_le_left short, le_of_add_le_right short⟩, products, inverses, U, ⊥, fun a => ⟨?_, ?_⟩, 0,
      source⟩, rfl, rfl⟩
  · rintro rfl
    exact ⟨1, ⟨.one, .nil, by simp⟩, by rw [sub_self, one]⟩
  · rintro ⟨h, retains, eq⟩
    rwa [eq_one_of_retains retains, sub_self, ← one, Equiv.apply_eq_iff_eq] at eq

end QL.Stab
