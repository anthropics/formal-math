/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartFive
public import QLStatement.Base.Number.NumberField
import QL.Comb.List.Blocks
import QL.Papers.P01.Circuits
import QL.Papers.P01.Pairs
import QL.Papers.P01.Stabilizers
public import QL.P01.Four.Given
import QL.P01.Part1.Written.BoxCount
import QL.P01.Four.Groups.Scaled
import QL.P01.Four.Groups.Theorems
import QL.P01.Adjoint.Decomposition.Staged
import QL.P01.Ball.Written
import QL.P01.Witness.Series

/-! # Paper 1: Theorem 37.13 follows from the statement on the printed circuit -/

public section

namespace QL.P01

open Crypto Matrix Pair Four Stab
open scoped Pointwise

private theorem getElem?_flatMap_range {α : Type} {m : ℕ} (hm : 0 < m) (l : List α) (k : ℕ) :
    (l.flatMap fun t => (List.range m).map (t, ·))[k]? = l[k / m]?.map (·, k % m) := by
  rw [List.getElem?_flatMap_div (by simp) hm]
  cases l[k / m]? <;> simp [Nat.mod_lt k hm]

private theorem representedBy_eq {r D κ n : ℕ} (hκ : 2 ≤ κ) (basis : Fin D → Square r ℚ) :
    representedBy (n := n) κ basis = ofBits κ basis fun _ => 2 := by
  ext1 s
  rw [ofBits_eq_sum]
  refine Finset.sum_congr rfl fun t _ => congrArg (fun a : ℕ => (a * 2) • basis t) ?_
  rw [bitsNum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [places, show κ + 1 - 2 = κ - 1 by omega, getElem?_flatMap_range (by omega)]
  by_cases lt : k.1 / (κ - 1) < D
  · simp [lt, Fin.ext_iff]
  · simp [List.getElem?_eq_none (l := List.finRange D) (by simpa using lt), (t.2.trans_le (not_lt.1 lt)).ne']

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {c b κ : ℕ} {S : Matrix ι ι ℚ} {L N Ω} {x : Fin c → Matrix ι ι ℚ}
  {x' : Fin b → Matrix ι ι ℚ}

/-- A string is that of `X` if and only if the matrix that it represents is `X` modulo `2^κ 𝔯`. -/
private theorem eq_toBits_iff (h : Rows S L N Ω κ x x') {X} (hX : X ∈ (2 : ℤ) • rr L N Ω) {s} :
    s = toBits κ (Fin.append x x') (fun _ => 2) (κ * (c + b) - (c + b)) X ↔
      X - ofBits κ (Fin.append x x') (fun _ => 2) s ∈ (2 : ℤ) ^ κ • rr L N Ω := by
  rw [← h.setup.code_of h.adapted h.len hX, ← h.setup.of_eq_iff hX (h.adapted.ofBits_mem s), eq_comm,
    ← Equiv.eq_symm_apply, h.setup.code_symm]

end

variable {G : Type} [Gates G] [Gates.Matrices G] {p : LevelTwoParameters G} {T : ℕ}

/-- The same parameters. -/
private abbrev LevelTwoParameters.toPar (p : LevelTwoParameters G) : SecondPar G :=
  ⟨p.c, p.b, p.κ, p.d, p.product, p.inverse, p.circuits.toCircuits⟩

private theorem LevelTwoInput.rows (y : LevelTwoInput p T) (hc : 1 ≤ p.c) (hb : 1 ≤ p.b) (hκ : 7 ≤ p.κ) :
    Rows y.form y.L y.N y.Ω p.κ y.first y.second :=
  have pair := isPair_iff.1 y.pair
  ⟨pair, y.singletons, ⟨rr_mul_rr pair.le, hb, hc, y.independent, y.spans.trans operatorRing_eq,
    operatorRing_eq (L := y.L) ▸ y.annihilates⟩, hκ⟩

/-- The same input. -/
private noncomputable def LevelTwoInput.toData (y : LevelTwoInput p T) (hc : 1 ≤ p.c) (hb : 1 ≤ p.b) (hκ : 7 ≤ p.κ)
    (short : leafCount p.product ≤ T ∧ leafCount p.inverse ≤ T) : SecondData p.toPar T :=
  have rows := y.rows hc hb hκ
  { y with
    S := y.form
    pair := rows.pair
    single := rows.single
    core := rows.core
    short
    mul := y.product
    inv := y.inverse
    source := (GivenCircuits.hide_iff (Γ := GroupOn y.law) ..).1 y.hides
    strings := by
      let e : Elt y.law ≃ GamTwo y.L y.N y.Ω p.κ := rows.code.symm
      have product (g g' : Elt y.law) : e (g * g') = e g * e g' := by
        have mem {s} := rows.adapted.ofBits_mem (κ := p.κ) (n := p.toPar.n) s
        have expand (A B C : Square y.r ℚ) : A + B + A * B - C = (1 + A) * (1 + B) - (1 + C) := by noncomm_ring
        have near := y.multiplies g g'
        rw [representedBy_eq (by omega), operatorRing_eq] at near
        refine ((rows.setup.of_mul_of mem mem).trans ((rows.setup.of_eq_iff
          (add_mem (add_mem mem mem) (rows.setup.mul_le (Submodule.mul_mem_mul mem mem))) mem).2 ?_)).symm
        exact (expand ..).symm ▸ near
      let iso : Elt y.law ≃* GamTwo y.L y.N y.Ω p.κ := ⟨e, product⟩
      refine .trans ?_ (rows.setup.strings_eq rows.adapted rows.len).symm
      have back (g) : rows.code (iso g) = g := rows.code.apply_symm_apply g
      simp only [Strings.of, Strings.mk.injEq]
      exact ⟨(back 1).symm.trans (congrArg _ iso.map_one),
        funext₂ fun g g' => (back _).symm.trans (congrArg _ (iso.map_mul g g')),
        funext fun g => (back _).symm.trans (congrArg _ (iso.map_inv g))⟩
    image g := by
      have := rows.pair.latL
      refine (y.image g).trans ?_
      rw [isometryGroup_eq, representedBy_eq (by omega), operatorRing_eq]
      refine ⟨fun ⟨h, mem, near⟩ => ⟨h, (retains_iff rows.pair.posDef).2 ⟨h, mem, rfl⟩,
        (eq_toBits_iff rows mem.2).2 (sub_sub h.1 1 _ ▸ near)⟩, fun ⟨_, retains, same⟩ => ?_⟩
      obtain ⟨h, mem, rfl⟩ := (retains_iff rows.pair.posDef).1 retains
      exact ⟨h, mem, sub_sub h.1 1 _ ▸ (eq_toBits_iff rows mem.2).1 same⟩ }

omit [Gates.Matrices G] in
private theorem LevelTwoParameters.copies_eq (p : LevelTwoParameters G) : p.copies = sz₂ p.c p.b p.d p.κ := by
  rw [sz₂, hh, wW_eq]; rfl

/-- The input, under the hypotheses of the theorem. -/
private noncomputable abbrev LevelTwoInput.data (y : LevelTwoInput p T) (ok : p.Admissible T) : SecondData p.toPar T :=
  y.toData ok.1 ok.2.1 ok.2.2.1
    ⟨(leafCount_le_length_bitsOf _).trans ok.2.2.2.2.1, (leafCount_le_length_bitsOf _).trans ok.2.2.2.2.2.1⟩

omit [Gates.Matrices G] in
private theorem LevelTwoParameters.Admissible.toPar (ok : p.Admissible T) : p.toPar.given.Within T ∧ 7 ≤ p.κ ∧
    (p.κ - 1) * (1 + (p.c + p.b)) ≤ T ∧ 1 ≤ p.d ∧ p.d ≤ T ∧ p.toPar.given.WF :=
  have ⟨_, _, hκ, series, _, _, pos, le, wf, wf', small, small'⟩ := ok
  ⟨⟨small.trans (by omega), small'.trans (by omega)⟩, hκ, series, pos, le, wf, wf'⟩

private theorem findsLevelTwoStabilizer [Means] [Sixteenth] {𝒢 : GateSet} {p : LevelTwoParameters 𝒢.Gate} {T C : ℕ}
    {P among} (ok : p.Admissible T) (h : ∀ x : SecondData p.toPar T,
      IntLat.UniformList 𝒢 P C p.toPar.n T p.toPar (sz₂ p.c p.b p.d p.κ * (T + 2) ^ C) ((T + 2) ^ C)
        ((p.κ - 1) * (p.c + p.b)) (fun x : ({x} : Set _) => x.1.trial) among ∧
      ∃ K, x.trial.HasLaw K ∧ Stab.FindsGenerators (Elt.code _) K x.H ((p.κ - 1) * (p.c + p.b))
        (1 / 16 + sz₂ p.c p.b p.d p.κ * (x.ε₁ + 4 * 2 ^ (-(p.d : ℝ) / 2)))) : FindsLevelTwoStabilizer P C p T := by
  refine .of_singletons (Nat.mul_pos (by have := ok.2.2.1; omega) (Nat.add_pos_left ok.1 _)) fun y => ?_
  obtain ⟨uniform, finds⟩ := h (y.data ok)
  rw [p.copies_eq]
  refine (ReturnsList.of_uniformList (uniform.among (Set.subset_univ _))
    (Φ := fun _ => FindsGenerators y.H (1 / 16 + sz₂ p.c p.b p.d p.κ * (y.ε₁ + 4 * (2 : ℝ) ^ (-(p.d : ℝ) / 2))))
    fun ⟨_, same⟩ => ?_).comap (fun _ => ⟨_, rfl⟩) (fun ⟨_, same⟩ => same ▸ rfl) fun _ _ => id
  obtain rfl := same
  exact finds.imp fun _ => And.imp_right fun found _ => FindsGenerators.of_law found

theorem theorem_37_13 : Theorem_37_13 := fun 𝒢 elementary => by
  obtain ⟨table, words⟩ := elementary.exists_worded
  obtain ⟨s, C, writes⟩ := (Four.stabilizer_circuit words).exists
  refine ⟨s.det, C, fun p T ok => ?_⟩
  obtain ⟨within, hκ, series, pos, le, wf⟩ := ok.toPar
  obtain ⟨uniform, -, finds⟩ := writes p.toPar T within hκ series pos le wf
  exact @findsLevelTwoStabilizer _ .printed _ _ _ _ _ _ ok fun x => ⟨uniform _ (Set.injOn_singleton ..), (finds x).2⟩

open GateSet Sieve F2 in
/-- The number of gates `V` is the exponent of the factor by which the amplitudes change if `c V` replaces `V`. -/
theorem theorem_37_13_applications_of [Sixteenth]
    (h : ∀ 𝒢 : GateSet, 𝒢.Elementary → ∃ P C, ∀ l V, Four.StabilizerOpenAt (l := l) 𝒢 V P C) :
    Theorem_37_13_applications := fun 𝒢 elementary => by
  obtain ⟨P, C, circuits⟩ := h 𝒢 elementary
  refine ⟨P, C, fun p₀ V T => ?_⟩
  intro p ok ⟨y⟩
  let D := p₀.circuits.toCircuits
  let q V : SecondPar (𝒢.adjoin V).Gate := ⟨p₀.c, p₀.b, p₀.κ, p₀.d, p₀.product, p₀.inverse, D.boxed V⟩
  obtain ⟨within, hκ, series, pos, le, wf⟩ := ok.toPar
  have written V (x : SecondData (q V) T) within wf :=
    circuits _ V (q V) T (D.open_boxed V) within hκ series pos le wf |>.imp (· {x} (Set.injOn_singleton ..)) (· x)
  have listed V (x : SecondData (q V) T) within wf : ∃ U ∈ forwards 𝒢 V,
      U.IsUniform P (UnaryNumber.mk (q V).n, UnaryNumber.mk T, q V) ((T + 2) ^ C) ∧
        x.trial.Reached U.gates (U.join (bitsOf x.x) [] 0) :=
    have ⟨_, _, _, uniform⟩ := (written V x within wf).1
    have ⟨U, free, lists, _, _, _, carries⟩ := uniform ⟨⟨x, rfl⟩⟩
    ⟨U, free, lists, carries.reached ⟨x, rfl⟩⟩
  let x : SecondData (q V) T := y.data ok
  refine ⟨findsLevelTwoStabilizer ok fun x => written V x within wf, fun 𝒞 uniform => ?_⟩
  have same V' : enc (UnaryNumber.mk (q V).n, UnaryNumber.mk T, q V) =
      enc (UnaryNumber.mk (q V').n, UnaryNumber.mk T, q V') :=
    congrArg (fun d : BinaryTree => enc (UnaryNumber.mk (q V).n, UnaryNumber.mk T, p₀.c, p₀.b, p₀.κ, p₀.d, p₀.product,
      p₀.inverse, d))
      (enc_boxed (D := D) V')
  have turn c (hc : ‖c‖ = 1) : ∃ R', Trial.Scaled (c ^ prepCount₂ p₀.c p₀.b p₀.d p₀.κ) x.trial R' ∧
      ∃ U : Common.QuantumCircuit (𝒢.adjoin (turned V hc)).Gate,
        U.IsUniform P (UnaryNumber.mk (q V).n, UnaryNumber.mk T, q (turned V hc)) ((T + 2) ^ C) ∧
          R'.Reached U.gates (U.join (bitsOf x.x) [] 0) := by
    obtain ⟨ε, source⟩ := source_turned hc x.source
    obtain ⟨U, -, lists, run⟩ := listed (turned V hc) { x with ε₁ := ε, source }
      ⟨within.1, (size_boxed _).trans_le within.2⟩ (wf_turned hc wf)
    refine ⟨_, ?_, U, lists, run⟩
    simp only [SecondData.trial, q, action_turned hc]
    exact scaled_stabilizer hκ _ _ (Staged.mat_smul_seq (mat_prepare_turned hc x.x) _)
  have counts :=
    countP_of_listed (fun V => (UnaryNumber.mk (q V).n, UnaryNumber.mk T, q V)) same (listed V x within wf) turn
    uniform
  exact ⟨counts.1.trans_le ((prepCount₂_le pos).trans_eq p₀.copies_eq.symm), counts.2⟩

/-- The hypotheses can be met: the pair `2ℤ² ⊆ ℤ²`. -/
private theorem exists_input {𝒢 : GateSet} (elementary : 𝒢.Elementary) : ∃ (p : LevelTwoParameters 𝒢.Gate) (T : ℕ),
    p.Admissible T ∧ p.circuits.prep.size < T ∧ Nonempty (LevelTwoInput p T) := by
  obtain ⟨⟨c, b, κ, d, mul, inv, a, m, w, prep, act⟩, T, small, hκ, series, pos, le, wf, x, -⟩ :=
    exists_secondData elementary
  have rows : Rows x.S x.L x.N x.Ω κ x.first x.second := ⟨x.pair, x.single, x.core, hκ⟩
  have more : T ≤ 3 * T := by omega
  have slower {ι α β : Type} [Enc α] [Enc β] {d} {y : ι → α} {f : ι → β} (h : Describes d T y f) :
      Describes d (3 * T) y f :=
    have ⟨P, S, described, runs⟩ := h
    ⟨P, S, described, fun i => (runs i).mono (mod_cast more) le_rfl fun _ => id⟩
  have short d (hd : leafCount d ≤ T) : bitSize (d : ProgramTable.Table × ℕ) ≤ 3 * T :=
    (length_bitsOf_le d).trans (by omega)
  have two : 2 ≤ κ := le_trans (by decide) hκ
  have := x.pair.latL
  have mem {s} := rows.adapted.ofBits_mem (κ := κ) (n := κ * (c + b) - (c + b)) s
  refine ⟨⟨c, b, κ, d, mul, inv, a, m, w, prep, act⟩, 3 * T, ⟨x.core.one_le_c, x.core.one_le_b, hκ, series.trans more,
    short _ x.short.1, short _ x.short.2, pos, le.trans more, wf.1, wf.2, small.1.trans (by omega), small.2⟩,
    small.1.trans_lt (by have := pos.trans le; omega), ⟨
    { x with
      form := x.S
      pair := isPair_iff.2 x.pair
      singletons := x.single
      independent := x.core.indep
      spans := x.core.span.trans operatorRing_eq.symm
      annihilates := operatorRing_eq (L := x.L) ▸ x.core.mem
      product := slower x.mul
      inverse := slower x.inv
      hides := (GivenCircuits.hide_iff (Γ := Elt x.law) ..).2 x.source
      multiplies g g' := ?_
      image g := (x.image g).trans ?_ }⟩⟩
  · have expand (A B C : Square x.r ℚ) : A + B + A * B - C = (1 + A) * (1 + B) - (1 + C) := by noncomm_ring
    rw [representedBy_eq two, operatorRing_eq]
    dsimp only
    exact expand .. ▸ (eq_toBits_iff rows (add_mem (add_mem mem mem)
      (rows.setup.mul_le (Submodule.mul_mem_mul mem mem)))).1 (congrFun₂ (congrArg Strings.mul x.strings) g g')
  · rw [isometryGroup_eq, representedBy_eq two, operatorRing_eq]
    refine ⟨fun ⟨_, retains, same⟩ => ?_, fun ⟨h, mem, near⟩ => ⟨h, (retains_iff rows.pair.posDef).2 ⟨h, mem, rfl⟩,
      (eq_toBits_iff rows mem.2).2 (sub_sub h.1 1 _ ▸ near)⟩⟩
    obtain ⟨h, mem, rfl⟩ := (retains_iff rows.pair.posDef).1 retains
    exact ⟨h, mem, sub_sub h.1 1 _ ▸ (eq_toBits_iff rows mem.2).1 same⟩

/-- The hypotheses can also be met with `Prep` as a further gate. -/
example {𝒢 : GateSet} (elementary : 𝒢.Elementary) : ∃ (p₀ : LevelTwoParameters 𝒢.Gate) (V : _) (T : ℕ),
    let p : LevelTwoParameters (𝒢.adjoin V).Gate := { p₀ with circuits := givenWithGate V p₀.circuits.actGates }
    p.Admissible T ∧ Nonempty (LevelTwoInput p T) := by
  obtain ⟨p, T, ⟨a, b, c, d, e, f, g, i, wf, wf', -, small'⟩, small, ⟨y⟩⟩ := exists_input elementary
  obtain ⟨V, circuits, hides⟩ := p.circuits.exists_gate wf wf' small small'
  exact ⟨p, V, T, ⟨a, b, c, d, e, f, g, i, circuits⟩, ⟨{ y with hides := hides (GroupOn y.law) _ _ _ _ _ y.hides }⟩⟩

end QL.P01
