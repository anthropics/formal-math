/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartFive
public import QLStatement.Base.Number.NumberField
public import QLStatement.Base.Machine.Run
public import QLStatement.Base.Model.Quantum
public import QLStatement.Base.Registers.Distance
import QL.Papers.P01.Circuits
import QL.Papers.P01.Pairs
import QL.Papers.P01.Five
import QL.Papers.P01.Hermite
import QL.P01.Part1.Written.BoxCount
import QL.Given.Interp.Coin
import QL.Quantum.Staged.Long.Nested
import QL.Quantum.Staged.Long.Held
import QL.Quantum.Staged.Written.Uniform
import QL.P01.Four.Groups.Given
import QL.P01.Adjoint.Decomposition.Split
import QL.P01.SharpEnds.WrittenGroups
import QL.P01.Pair.Signs
import QL.Data.Sizes.Total
import QL.P01.Witness.Circuits

/-! # Paper 1: Theorems 36.3, 37.14 and Corollary 36.5 as results -/

public section

namespace QL.P01

open Crypto Matrix Pair
open scoped Pointwise

variable {r β k : ℕ} {p : ChainParameters} {x : ChainInput r}

/-- The same numbers. -/
private def ChainParameters.toGenPar (p : ChainParameters) : GenPar := ⟨p.D, p.D₂, p.μ, p.R₁sq, p.Rsq⟩

/-- The same data. -/
private def ChainInput.toGenInput (x : ChainInput r) : GenInput r (Ix.fin r).T :=
  ⟨x.G, x.basisL, x.basisN, x.sets, x.chain, x.v, x.v'⟩

private theorem ChainParameters.Admissible.within (h : p.Admissible r β) : p.toGenPar.Within r β :=
  have ⟨_, _, _, _, _, _, _, _, rank, first, second⟩ := h
  ⟨rank, (leafCount_le_length_bitsOf _).trans first, (leafCount_le_length_bitsOf _).trans second⟩

private theorem ChainInput.term_eq (j : ℕ) : (x.toGenInput.query p.toGenPar).term j = x.term j := by
  simp only [GenQuery.term, GenInput.query, toGenInput, term, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases x.chain[j]? <;> simp

private theorem ChainInput.ring_eq : (x.toGenInput.query p.toGenPar).ring = x.ring := operatorRing_eq.symm

private theorem ChainInput.Valid.toValid (h : x.Valid p β) (hp : p.Admissible r β) :
    (x.toGenInput.query p.toGenPar).Valid :=
  have ⟨one_le_r, one_le_D, D_le, len_le, mem, R₁_pos, one_le_R, _⟩ := hp
  have basis : IsBasis x.basisL x.L ℚ := ⟨h.bases.1, rfl⟩
  have basis' : IsBasis x.basisN x.N ℚ := ⟨h.bases.2, rfl⟩
  { params := { one_le_r, one_le_D, D_le, len_le, mem, R₁_pos, one_le_R }
    pair := isPair_iff.1 ⟨h.form, basis'.isLattice (by simp), basis.isLattice (by simp), h.pair, one_le_r⟩
    endStr := h.nonempty
    rank := ring_eq (x := x) (p := p) ▸ h.rank
    length := (List.length_map ..).trans h.length
    chain := funext (term_eq (x := x) (p := p)) ▸ isAdmissibleChain_iff.1 (ring_eq (x := x) (p := p) ▸ h.chain)
    dim j hj := by
      rw [term_eq, term_eq]
      exact h.dimension j hj
    index := term_eq (x := x) (p := p) 0 ▸ ring_eq (x := x) (p := p) ▸ h.index
    frame := (isFullRankSet_iff h.form).1 h.short
    frame' := Rat.cast_div (α := ℝ) p.Rsq p.R₁sq ▸ (isFullRankSet_iff h.form).1 (toBilin'_eq_bilin x.G ▸ h.dualShort :)
    basis
    basis' }

private theorem ChainInput.valid_of (valid : (x.toGenInput.query p.toGenPar).Valid) (bits : bitSize x ≤ β) :
    x.Valid p β :=
  have term := term_eq (x := x) (p := p)
  have ring := ring_eq (x := x) (p := p)
  { bits
    form := valid.pair.posDef
    bases := ⟨valid.basis.indep, valid.basis'.indep⟩
    pair := valid.pair.le
    nonempty := valid.endStr
    rank := ring ▸ valid.rank
    length := (List.length_map ..).symm.trans valid.length
    chain := funext term ▸ ring ▸ isAdmissibleChain_iff.2 valid.chain
    dimension j hj := term j ▸ term (j + 1) ▸ valid.dim j hj
    index := term 0 ▸ ring ▸ valid.index
    short := (isFullRankSet_iff valid.pair.posDef).2 valid.frame
    dualShort := by
      rw [toBilin'_eq_bilin]
      exact (isFullRankSet_iff valid.pair.posDef).2 (Rat.cast_div (α := ℝ) p.Rsq p.R₁sq ▸ valid.frame') }

/-- The tie to the printed circuit `R` is dropped. -/
private theorem findsIsometries {α : Type} [Enc α] {𝒢 : GateSet} {P : Prog Empty Empty} {C : ℕ} {told : α} {bound : ℝ}
    {ok : ChainInput r → Prop} {fine : GenQuery r (Ix.fin r).T → Prop}
    (imp : ∀ x, x.Valid p β → ok x → fine (x.toGenInput.query p.toGenPar))
    {R : GenData (.fin r) r β p.toGenPar fine → Trial (List (Square r ℚ))}
    (uniform : IntLat.UniformList 𝒢 P C r β told (bound * (β + 2) ^ C) ((β + 2) ^ C) p.generators R)
    (output : ∀ y, ∃ K, (R y).HasLaw K ∧ (y.1.query p.toGenPar).Returns K) :
    FindsIsometries 𝒢 P C r β p told bound ok := fun ⟨input⟩ => by
  let data (x : {x : ChainInput r // x.Valid p β ∧ ok x}) : GenData (.fin r) r β p.toGenPar fine :=
    ⟨x.1.toGenInput, (leafCount_le_length_bitsOf _).trans x.2.1.bits, imp _ x.2.1 x.2.2⟩
  have all := ReturnsList.of_uniformList uniform
    (Φ := fun y => GeneratorsOf (y.1.query p.toGenPar).group (1 / 4)) fun y =>
      (output y).imp fun K => And.imp_right fun returns probability between =>
        ⟨(between _).2.antisymm ((K.pr_eq_one returns.sound).ge.trans (between _).1),
          le_trans (by norm_num) (returns.complete.trans (between _).1)⟩
  obtain ⟨𝒞, κ, wf, listed, size, space, entries, law⟩ := all ⟨data input⟩
  refine ⟨𝒞, κ, wf, listed, size, space, entries, fun x => ?_⟩
  dsimp only
  rw [isometryGroup_eq, ← ChainInput.term_eq (p := p)]
  exact law (data x)

theorem theorem_36_3 : Theorem_36_3 := fun _ elementary =>
  have ⟨_, words⟩ := elementary.exists_worded
  have ⟨s, C, circuit⟩ := generators_circuit words
  ⟨s.det, C, fun r β p hp =>
    have ⟨uniform, output⟩ := circuit (.fin r) r β p.toGenPar hp.within
    findsIsometries (fun _ valid _ => valid.toValid hp) uniform output⟩

theorem theorem_37_14 : Theorem_37_14 := ⟨Four.C₄, fun _ elementary =>
  have ⟨_, words⟩ := elementary.exists_worded
  have ⟨s, C, circuit⟩ := second_circuit words
  ⟨s.det, C, fun r β k p hp one_le le zero =>
    have ⟨uniform, output⟩ := circuit (.fin r) r β k p.toGenPar hp.within
    findsIsometries (fun x valid ok =>
      { valid.toValid hp with zero, single := ok.1, one_le, le, border := x.ring_eq (p := p) ▸ ok.2 }) uniform output⟩⟩

/-- A register that holds a list is read as this list after identity matrices. -/
private theorem entries_eq {a n κ o w : ℕ} {z : BitVec w} {l : List (Square r ℚ)} {s} (holds : HoldsList n κ l s)
    (wide : o = n * κ) (begins : s <+: .ofFn fun k : Fin o => z.getLsbD (a + k)) :
    entries a n κ z = List.replicate (n - l.length) 1 ++ l := by
  obtain ⟨count, short, rfl⟩ := holds
  subst wide
  set cells := List.replicate (n - l.length) [] ++ l.map (true :: bitsOf ·)
  have length : cells.length = n := by simp [cells, count]
  have whole : (List.range n).flatMap (fun k => (List.range κ).map fun i => z.getLsbD (a + k * κ + i)) =
      .ofFn fun k : Fin (n * κ) => z.getLsbD (a + k) := by
    clear begins length count
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, ih]
      refine List.ext_getElem (by simp [Nat.succ_mul]) fun i _ _ => ?_
      by_cases lt : i < n * κ
      · simp [lt]
      · simp [List.getElem_append, lt, add_assoc, Nat.add_sub_cancel' (not_lt.1 lt)]
  have same := begins.eq_of_length (by simp [List.length_flatMap, length])
  have each : (List.range n).map (fun k => (List.range κ).map fun i => z.getLsbD (a + k * κ + i)) =
      cells.map (List.takeD κ · false) :=
    (List.eq_iff_flatten_eq ..).2 ⟨(whole.trans same.symm :), by simp [Function.comp_def, length]⟩
  refine (List.map_map (g := fun u => (Common.reading u).getD 1) ..).symm.trans ?_
  rw [each]
  simp only [cells, List.map_append, List.map_replicate, List.map_map]
  congr 1
  · have blank : (Common.reading (List.takeD κ [] false) : Option (Square r ℚ)) = none :=
      Option.eq_none_iff_forall_ne_some.2 fun y e => by
        cases κ <;> simpa [List.replicate_succ] using Common.reading_eq_some.1 e
    rw [blank, Option.getD_none]
  · refine (List.map_congr_left fun y hy => ?_).trans l.map_id
    exact congrArg (·.getD 1) (Common.reading_eq_some.2 (prefix_takeD (short y hy)))

private theorem isRationalHermiteForm {X : Sublattice r} (fg : X.FG) : IsRationalHermiteForm (hermiteBasis X) := by
  have dim : r = QCoord.dim (Fin r → ℚ) := ((Nat.mul_one _).trans (Enumeration.card_fin r)).symm
  have form {k n} (e : r = n) {T : Matrix (Fin k) (Fin n) ℤ} (h : IsHNF T) : IsHNF (T.submatrix id (Fin.cast e)) := by
    subst e
    exact h
  refine ⟨_, zDen X, _, zDen_pos fg, (form dim (hnfBasis_spec (finrank_zInt fg)).1),
    congrArg List.ofFn (funext fun i => funext fun j => ?_)⟩
  have position : (Enumeration.equiv (Fin r)).symm j = Fin.cast (Enumeration.card_fin r).symm j :=
    (Equiv.symm_apply_eq _).2 (List.getElem_finRange (i := j) (by simp)).symm
  have place : finProdFinEquiv ((Enumeration.equiv (Fin r)).symm j, (0 : Fin 1)) = Fin.cast dim j :=
    Fin.ext (by simp [position])
  exact (congrArg (fun q => (zDen X : ℚ)⁻¹ * (hnfBasis _ (zInt (zDen X) X) i q : ℤ)) place).trans
    (div_eq_inv_mul ..).symm

/-- What the decomposition circuit returns is a sorted list of HNF bases. -/
private theorem sorted_of_occurs {n : ℕ} {L : Sublattice r} (fg : L.FG) {𝒢 : Trial (List (Square r ℚ))} {l}
    (occurs : (splittingTrial n L 𝒢).Occurs l) :
    (∀ basis ∈ l, IsRationalHermiteForm basis) ∧ l.Pairwise (bitsOf · ≤ bitsOf ·) := by
  obtain ⟨h, -, last⟩ := Trial.occurs_bind.1 occurs
  obtain rfl := (PMF.mem_support_pure_iff ..).1 ((Trial.HasLaw.fold _ _ _ _ _).mem_support.2 last)
  refine ⟨List.forall_mem_map.2 fun P mem => ?_, pairwise_sortedImages ..⟩
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 ((List.mem_insertionSort _).1 mem)
  exact isRationalHermiteForm (fg.map _)

/-- A subgroup has only one basis in Hermite normal form. -/
private theorem IsRationalHermiteForm.unique {b b' : List (Fin r → ℚ)} (h : IsRationalHermiteForm b)
    (h' : IsRationalHermiteForm b') (same : spannedBy b = spannedBy b') : b = b' := by
  obtain ⟨k, d, T, pos, form, rfl⟩ := h
  obtain ⟨k', d', T', pos', form', rfl⟩ := h'
  have scaled {k} {T : Matrix (Fin k) (Fin r) ℤ} (form : IsHNF T) {c : ℕ} (pos : 0 < c) :
      IsHNF ((c : ℤ) • T) := form.smul (mod_cast pos)
  have le {k k' d d' : ℕ} {T : Matrix (Fin k) (Fin r) ℤ} {T' : Matrix (Fin k') (Fin r) ℤ} (pos : 0 < d) (pos' : 0 < d')
      (le : spannedBy (.ofFn fun i j => (T i j : ℚ) / d) ≤ spannedBy (.ofFn fun i j => (T' i j : ℚ) / d')) :
      rowSpan ((d' : ℤ) • T) ≤ rowSpan ((d : ℤ) • T') := by
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)
    have mem := le (Submodule.subset_span (List.mem_ofFn.2 ⟨i, rfl⟩))
    simp only [spannedBy, List.mem_ofFn'] at mem
    obtain ⟨z, sum⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 mem
    refine (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨z, funext fun j => Int.cast_injective (α := ℚ) ?_⟩
    have entry : (∑ c, z c * T' c j : ℚ) / d' = T i j / d := by
      simpa [Finset.sum_div, mul_div_assoc] using congrFun sum j
    rw [div_eq_div_iff (by positivity) (by positivity)] at entry
    simp only [Finset.sum_apply, Pi.smul_apply, row_apply, Matrix.smul_apply, smul_eq_mul,
      mul_left_comm _ (d : ℤ), ← Finset.mul_sum]
    push_cast
    linarith
  have rows := (le pos pos' same.le).antisymm (le pos' pos same.ge)
  obtain rfl : k = k' := by
    simpa using (finrank_span_eq_card (scaled form pos').linearIndependent).symm.trans
      ((congrArg (fun X : Submodule ℤ (Fin r → ℤ) => Module.finrank ℤ X) rows).trans
        (finrank_span_eq_card (scaled form' pos).linearIndependent))
  refine congrArg List.ofFn (funext₂ fun i j => ?_)
  rw [div_eq_div_iff (by positivity) (by positivity), mul_comm, mul_comm (T' i j : ℚ)]
  exact_mod_cast congrFun₂ ((scaled form pos').eq_of_rowSpan_eq (scaled form' pos) rows) i j

private theorem spannedBy_hermiteBasis {X : Sublattice r} (fg : X.FG) : spannedBy (hermiteBasis X) = X := by
  simpa only [spannedBy, List.mem_ofFn'] using! (isBasis_zgen fg).spannedLattice_eq

/-- The construction determines its output. -/
private theorem IsDecomposition.unique {L : Sublattice r} {h l l'} (first : IsDecomposition L h l)
    (second : IsDecomposition L h l') : l = l' := by
  have bases {l} (forms : ∀ basis ∈ l, IsRationalHermiteForm basis) : (spans (ι := Fin r) l).map hermiteBasis = l := by
    refine List.map_map.trans ((List.map_congr_left fun b mem => ?_).trans l.map_id)
    have fg : (spannedBy b).FG := Submodule.fg_span (List.finite_toSet b)
    exact (isRationalHermiteForm fg).unique (forms b mem) (spannedBy_hermiteBasis fg)
  have perm := (first.1.trans second.1.symm).map hermiteBasis
  rw [bases first.2.1, bases second.2.1] at perm
  exact perm.eq_of_pairwise (fun _ _ _ _ le ge => Enc.Injective.inj
    (BinaryTree.eq_of_prefixCode_prefix ((le_antisymm le ge).symm ▸ List.prefix_rfl : bitsOf _ <+:
      bitsOf _) List.prefix_rfl))
    first.2.2 second.2.2

/-- The text of the construction computes this output; empty entries, read as identity matrices, change nothing. -/
private theorem isDecomposition {L : Sublattice r} (fg : L.FG) (h : List (Square r ℚ)) (m : ℕ) : IsDecomposition L h
    ((sortedImages L ((List.replicate m 1 ++ h).foldl splitRound (0, [])).2).map hermiteBasis) := by
  have units : (List.replicate m (1 : Square r ℚ)).foldl splitRound (0, []) = (0, []) := by
    induction m with
    | zero => rfl
    | succ m ih => simpa [List.replicate_succ, splitRound, splitBy] using ih
  have finite {ps P} (mem : P ∈ sortedImages L ps) : P.FG := by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 ((List.mem_insertionSort _).1 mem)
    exact fg.map _
  rw [List.foldl_append, units, snd_foldl_splitRound]
  refine ⟨.trans (.of_eq (?_ : _ = sortedImages L _)) (List.perm_insertionSort ..),
    List.forall_mem_map.2 fun P mem => isRationalHermiteForm (finite mem), pairwise_sortedImages ..⟩
  exact List.map_map.trans
    ((List.map_congr_left fun P mem => spannedBy_hermiteBasis (finite mem)).trans (List.map_id _))

/-- The law of the output of the text is that of the construction, applied to the output of the given circuit. -/
private theorem prob_eq {𝒢 : GateSet} {𝒞 : Common.QuantumCircuit 𝒢.Gate} (wf : 𝒞.WellFormed) {n κ : ℕ}
    (cells : 𝒞.outputQubits = n * κ) {L : Sublattice r} (fg : L.FG) {x : List Bool} {A : Set (List (Square r ℚ))}
    (sure : circuitProbability 𝒞 x {s | ∃ h ∈ A, HoldsList n κ h s} = 1) {K}
    (law : (splittingTrial n L ((𝒞.measured x).map (entries 𝒞.inputQubits n κ))).HasLaw K) (S) :
    K.prob S = circuitProbability 𝒞 x {s | ∃ h, HoldsList n κ h s ∧ ∃ l ∈ S, IsDecomposition L h l} := by
  obtain ⟨μ, measured, register⟩ := exists_law_measured wf x
  rw [law.unique ((measured.map _).bind_pure fun _ => Trial.HasLaw.fold _ _ _ _ _)]
  rw [circuitProbability, ← register, PMF.pr_map] at sure ⊢
  rw [PMF.pr_map, PMF.pr_map]
  refine PMF.pr_congr_support fun z occurs => ?_
  have read {h s} (holds : HoldsList n κ h s) (begins : s <+: .ofFn fun k : Fin 𝒞.outputQubits =>
      z.getLsbD (𝒞.inputQubits + k)) : IsDecomposition L h ((sortedImages L
        (((entries 𝒞.inputQubits n κ z).take n).foldl splitRound (0, [])).2).map hermiteBasis) := by
    rw [List.take_of_length_le (by simp [entries]), entries_eq holds cells begins]
    exact isDecomposition fg ..
  obtain ⟨s, ⟨h, -, holds⟩, begins⟩ := PMF.mem_of_one_le_pr sure.ge occurs
  exact ⟨fun mem => ⟨s, ⟨h, holds, _, mem, read holds begins⟩, begins⟩,
    fun ⟨_, ⟨_, holds, _, mem, made⟩, begins⟩ =>
      Set.mem_of_eq_of_mem (s := S) ((read holds begins).unique made) mem⟩

theorem corollary_36_5 : Corollary_36_5 := fun 𝒢 elementary => by
  obtain ⟨_, words⟩ := elementary.exists_worded
  obtain ⟨s, C, circuit⟩ := splitting_over words
  refine ⟨s.det, C, fun r β n κ T p ok α _ told d 𝒞 space => ?_⟩
  intro X 𝔅 OfAtom parameters hp zero wf table short rank input pos entry cells room finds
  let fine (q : GenQuery r (Ix.fin r).T) := q.ValidSplit ∧ ok q.L q.N (endStr q.Ω)
  have bits (x : ChainInput r) : leafCount x.toGenInput ≤ (β + 1) / 2 ↔ bitSize x ≤ β := by
    have : bitSize x + 1 = 2 * leafCount x.toGenInput := length_bitsOf x.toGenInput
    omega
  have split (x : X) : (x.1.toGenInput.query p.toGenPar).ValidSplit :=
    { x.2.1.toValid hp with zero, single := x.2.2.1 }
  have generating : Generating 𝒞 n κ (.fin r) r ((β + 1) / 2) p.toGenPar fine T d (enc told) :=
    { valid _ := And.left
      listed := by
        obtain ⟨P₀, described, listed⟩ := table
        exact ⟨P₀, described, listed⟩
      short := ⟨(leafCount_le_length_bitsOf (d, told, n)).trans short, rank, input, entry⟩
      cells := ⟨pos, cells.ge⟩
      wf
      returns := by
        rintro ⟨y, small, valid, fits⟩
        let x : ChainInput r := ⟨y.S, y.b, y.b', y.Ω, y.chain, y.v, y.v'⟩
        obtain ⟨room, sound, complete⟩ := finds ⟨x, x.valid_of valid.toValid ((bits x).1 small), valid.single, fits⟩
        obtain ⟨μ, law, register⟩ := exists_law_measured wf (bitsOf y)
        have last : (y.query p.toGenPar).term 0 = (2 : ℤ) • x.ring := by
          rw [← x.ring_eq (p := p)]
          simpa [valid.zero] using! valid.chain.last
        have group : (y.query p.toGenPar).group = isometryGroup x.G x.L x.Ω ((2 : ℤ) • x.ring) :=
          (congrArg _ last).trans isometryGroup_eq.symm
        have read {S S' : Set (List (Square r ℚ))} (imp : ∀ l ∈ S, ∀ m, List.replicate m 1 ++ l ∈ S') :
            circuitProbability 𝒞 (bitsOf y) {s | ∃ l ∈ S, HoldsList n κ l s} ≤
              (μ.map (entries 𝒞.inputQubits n κ)).prob S' := by
          rw [circuitProbability, ← register, PMF.pr_map, PMF.pr_map]
          refine PMF.pr_mono _ ?_
          rintro z ⟨_, ⟨l, mem, holds⟩, begins⟩
          rw [Set.mem_preimage, entries_eq holds cells begins]
          exact imp l mem _
        have one : ∃ h ∈ (y.query p.toGenPar).group, h.1 = 1 :=
          ⟨1, ⟨(OrthE ..).one_mem, by simp⟩, rfl⟩
        refine ⟨room, _, law.map _, fun l hl => PMF.mem_of_one_le_pr (A := {l | AllIn l _})
          (sound.ge.trans (read fun l mem m g hg => ?_)) hl,
          le_trans (by norm_num) (complete.trans (read fun l mem m => ?_))⟩
        · exact (List.mem_append.1 hg).elim (fun unit => List.eq_of_mem_replicate unit ▸ one) (group ▸ mem g)
        · refine (congrArg _ (le_antisymm (Subgroup.closure_le _ |>.2 fun h hh => ?_)
            (Subgroup.closure_mono fun _ => List.mem_append_right _))).trans (group ▸ mem)
          exact (List.mem_append.1 hh).elim
            (fun unit => (Units.ext (List.eq_of_mem_replicate unit) : h = 1) ▸ one_mem _) (Subgroup.subset_closure ·) }
  obtain ⟨uniform, output⟩ := circuit _ r _ n κ T _ fine d (enc told) 𝒞 space generating room
  have algebra (x : X) : 𝔅 x = BBE x.1.G x.1.L x.1.N x.1.Ω := congrArg (_ ∩ SetLike.coe ·) operatorRing_eq
  have atoms (x : X) Q : OfAtom x Q ↔ ∃ a ∈ Pair.atoms (BBE x.1.G x.1.L x.1.N x.1.Ω), act a x.1.L = Q := by
    rw [← algebra]
    constructor
    · rintro ⟨a, mem, ne, least, e⟩
      exact ⟨a, ⟨mem, ne, least⟩, e⟩
    · rintro ⟨a, ⟨mem, ne, least⟩, e⟩
      exact ⟨a, mem, ne, least, e⟩
  let data (x : X) : GenData (.fin r) r ((β + 1) / 2) p.toGenPar fine :=
    ⟨x.1.toGenInput, (bits _).2 x.2.1.bits, split x, x.2.2.2⟩
  refine ⟨fun ⟨x⟩ 𝒟 listed => ?_, ?_, fun x empty Q => ?_⟩
  · obtain ⟨_, -, -, written⟩ := uniform
    obtain ⟨𝒟', among, listed', -⟩ := written ⟨data x⟩
    exact listed.unique listed' ▸ among.1
  · have listed : IntLat.UniformList 𝒢 s.det C r T _ _ _ r _ :=
      uniform.imp fun _ => .imp_right (.imp_right fun all some => (all some).imp fun _ => .imp_left fun _ => trivial)
    have laws := ReturnsList.of_uniformList listed
      (Φ := fun y probability => let q := y.1.query p.toGenPar
        ∃ K, ((splittingTrial n q.L (executed 𝒞 n κ y)).HasLaw K ∧
          Splits y.1.S q.L q.N (endStr y.1.Ω) (K.map Pair.spans)) ∧ ∀ S, K.prob S ≤ probability S)
      fun y => have ⟨K, both⟩ := output y
        ⟨K, both.1, fun _ between => ⟨K, both, fun S => (between S).1⟩⟩
    refine ReturnsList.imp (laws.comap data (fun _ => rfl) fun _ _ => id) fun x q apart found => ?_
    obtain ⟨K, ⟨law, splits⟩, le⟩ := found
    obtain rfl : q = K.prob := funext fun S => by linarith [le S, le Sᶜ, apart S, K.pr_add_pr_compl S]
    refine ⟨prob_eq wf cells (split x).pair.latL.fg (finds x).2.1 law, K.pr_eq_one fun l hl => ?_,
      le_trans (by norm_num) (splits.all.trans_eq ((PMF.pr_map ..).trans (congrArg _ (Set.ext fun l => ?_))))⟩
    · have ⟨projections, summands⟩ := splits.ok _ ((PMF.mem_support_map_iff ..).2 ⟨l, hl, rfl⟩)
      rw [toBilin'_eq_bilin]
      exact ⟨algebra x ▸ projections, fun Q hQ => ⟨(summands.summand Q hQ), summands.le Q hQ⟩,
        sorted_of_occurs (split x).pair.latL.fg (law.mem_support.1 hl)⟩
    · exact forall_congr' fun Q => iff_congr .rfl (atoms x Q).symm
  · have two := (split x).pair.levelTwo
    have all : BBE x.1.G x.1.L x.1.N [] = BB x.1.G x.1.L x.1.N := Set.inter_eq_left.2 fun _ h => rr_nil.ge h.2.2
    rw [atoms, empty, all, toBilin'_eq_bilin]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, atom, rfl⟩
      exact ⟨(two.summands.mapsTo atom.1).1, (two.atoms _ atom.1).1 atom, (two.summands.mapsTo atom.1).2⟩
    · rintro ⟨summand, indecomposable, le⟩
      obtain ⟨a, mem, rfl⟩ := two.summands.surjOn ⟨summand, le⟩
      exact ⟨a, (two.atoms _ mem).2 indecomposable, rfl⟩

/-- The hypotheses of both theorems are met in every rank. -/
private theorem exists_input (hr : 1 ≤ r) : ∃ (β : ℕ) (p : ChainParameters) (x : ChainInput r),
    p.Admissible r β ∧ p.μ = [] ∧ x.Valid p β ∧ (∀ A ∈ x.Ω, A.card = 1) ∧
      dimensionModTwo x.ring (annihilatorModTwo x.ring) ≤ 2 * r * r := by
  obtain ⟨q, inputs⟩ := Consistency.eventually_exists_genData hr
  obtain ⟨-, -, ⟨y, -, valid⟩⟩ := inputs.exists
  let p : ChainParameters := ⟨q.D, q.D₂, q.μ, q.R₁sq, q.Rsq⟩
  let x : ChainInput r := ⟨y.S, y.b, y.b', y.Ω, y.chain, y.v, y.v'⟩
  have numbers := valid.params
  have index : 2 ^ q.D₂ = 2 ^ q.D := by
    have last : (y.query q).term 0 = (2 : ℤ) • (y.query q).ring := by simpa [valid.zero] using valid.chain.last
    exact valid.index.symm.trans (last ▸ (relIndex_two_smul valid.pair.fg_rr).trans (congrArg _ valid.rank))
  refine ⟨r + bitSize x + bitSize q.R₁sq + bitSize q.Rsq, p, x, ⟨hr, numbers.one_le_D, numbers.D_le, numbers.len_le,
    numbers.mem, numbers.R₁_pos, numbers.one_le_R, (Nat.pow_right_injective le_rfl index).le, by omega, by
      dsimp only [p]; omega, by dsimp only [p]; omega⟩, valid.zero, ?_, valid.single,
    x.ring_eq (p := p) ▸ valid.border⟩
  exact ChainInput.valid_of valid.toValid (by omega)

/-- The circuit of Theorem 36.3 meets the hypotheses of Corollary 36.5, and there is an input. -/
example {𝒢 : GateSet} (elementary : 𝒢.Elementary) (hr : 1 ≤ r) : ∃ (β n κ T : ℕ) (p : ChainParameters)
    (told : UnaryNumber × UnaryNumber × ChainParameters) (d : ProgramTable.Table × ℕ)
    (𝒞 : Common.QuantumCircuit 𝒢.Gate) (space : ℝ), (∃ x : ChainInput r, x.Valid p β ∧ ∀ A ∈ x.Ω, A.card = 1) ∧
    p.Admissible r β ∧ p.μ = [] ∧ 𝒞.WellFormed ∧ (∃ P₀, IsDescriptionOf d P₀ ∧ 𝒞.IsUniform P₀ told T) ∧
    bitSize (d, told, n) ≤ T ∧ r ≤ T ∧ 𝒞.inputQubits ≤ T ∧ 0 < κ ∧ κ ≤ T ∧ 𝒞.outputQubits = n * κ ∧
    𝒞.SpaceAtMost space ∧ ∀ x : ChainInput r, x.Valid p β → bitSize x ≤ 𝒞.inputQubits ∧
      GeneratorsOf (isometryGroup x.G x.L x.Ω ((2 : ℤ) • x.ring)) (1 / 4)
        fun S => circuitProbability 𝒞 (bitsOf x) {s | ∃ l ∈ S, HoldsList n κ l s} := by
  obtain ⟨_, words⟩ := elementary.exists_worded
  obtain ⟨s, C, circuit⟩ := generators_circuit words
  obtain ⟨β, p, x, hp, zero, valid, single, -⟩ := exists_input hr
  obtain ⟨uniform, output⟩ := circuit (.fin r) r β p.toGenPar hp.within
  obtain ⟨𝒞, κ, wf, listed, -, room, cells, finds⟩ :=
    findsIsometries (ok := fun _ => True) (fun _ valid _ => valid.toValid hp) uniform output ⟨⟨x, valid, trivial⟩⟩
  obtain ⟨κ', pos, -, written⟩ := uniform
  obtain ⟨𝒞', -, listed', cells', -⟩ :=
    written ⟨⟨x.toGenInput, (leafCount_le_length_bitsOf _).trans valid.bits, valid.toValid hp⟩⟩
  obtain rfl := listed.unique listed'
  have series := (valid.toValid hp).series.1
  have some : 0 < p.generators := Finset.sum_pos (fun j mem => series.mu_pos j (Finset.mem_range.1 mem))
    (Finset.nonempty_range_iff.2 (Nat.ne_of_gt series.pos))
  obtain rfl : κ = κ' := Nat.eq_of_mul_eq_mul_left some (cells.symm.trans cells')
  obtain ⟨table, k, described⟩ := ProgramTable.exists_at nofun s.det
  let told := (UnaryNumber.mk r, UnaryNumber.mk β, p)
  refine ⟨β, _, κ, (β + 2) ^ C + bitSize ((table, k), told, p.generators) + r + 𝒞.inputQubits + κ, p, told, (table, k),
    𝒞, _, ⟨x, valid, single⟩, hp, zero, wf,
    ⟨_, described, (listed.mono (mod_cast by omega))⟩, by omega, by omega, by omega, pos,
    by omega, cells, room, fun y ok => ?_⟩
  have last : y.term 0 = (2 : ℤ) • y.ring := by simpa [zero] using ok.chain.2.2.1
  exact last ▸ finds ⟨y, ok, trivial⟩

end QL.P01
