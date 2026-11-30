/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.States.Circuits
public import QL.P01.Part1.States
public import QL.P01.Pair.Prepare.Recover
import QL.Quantum.Stages.Rules.Forms
import QL.P01.Four.System.PolySystem
import QL.P01.Pair.Prepare.Copy
import QL.Quantum.Built.Prepare.Regev.Circuit
import QL.Data.Sizes.Rules
import QL.Quantum.Built.Prepare.FineOp
import QL.P01.Pair.Poly
import QL.Quantum.Staged.Written.Applied
public import QL.P01.Written.Cleared
import QL.Poly.Tactic.Reuse.Unpack
import QL.Witness.Inputs

/-! # The circuits of Lemmas 32.2, 34.2, 37.10 and Theorem 34.3 are written out -/

public section

namespace QL.Iso

open Crypto Matrix Real Pair Four Ket Staged
open F2 (V)

variable {𝒢 : GateSet} {table : BinaryTree} (words : 𝒢.Worded table)

include words in
derive_inputs SolvePar at Common.Builds named le in
/-- Lemma 32.2: one program writes the circuits. -/
theorem solutions_circuit : ∃ᵈ (s : Tape.Source) (C : ℕ), SolutionsCircuit 𝒢 s.det C := by
  let := 𝒢.extra
  have := words.had
  let par (i : SolvePar) := (UnaryNumber.mk i.m, UnaryNumber.mk i.w)
  let Γ := Tape.shown par (·.w)
  have short : PBd (Tape.bare SolvePar.w) fun i => leafCount (par i) :=
    (((PBd.const 2).mul .sz).add (.const 2)).of_le fun i => by
      change leafCount (_, _) ≤ 2 * i.w + 2
      size [i.le]
  have told : Poly Γ par := ⟨.inp, short.via id .sz⟩
  unpack told with hm hw
  have fine : ((QCtx.of Γ).reg fun i => Matrix (Fin i.m) (Fin i.w) (ZMod 2) × V i.m).Fine :=
    (QCtx.Fine.of hw told.2).ext (QCtx.Reg.prod (.pi (.fin hm) (.bits hw.bd)) (.bits hm.bd))
  have circuit := Stab.stg_solveIf (rev := False) fine.ok hm hw (.const True) Poly.var.fst Poly.var.snd
  have zero : Poly Γ fun i => (0 : V i.w) := .pi_zero (.fin hw) (.const 0)
  obtain ⟨s, C, built⟩ := QStg.exists_builds words short fine
    (U := fun _ x => .seq (.map fun _ : Unit => 0) (Stab.solve x.1 x.2)) (circuit.onZero (fine.ok.poly zero))
  refine ⟨s, C, fun m w le => ⟨built ⟨m, w, le⟩, fun A b solvable y => ?_⟩⟩
  have state := congrFun (Stab.mat_solve A b ▸ Stab.solOp_mulVec solvable) y
  rw [mulVec_single_one] at state
  rw [Staged.mat_map_seq]
  refine state.trans ?_
  simp [uniformOn, Finset.sum_apply, Pi.single_apply, Fintype.card_subtype]

include words in
derive_inputs SystemPar at Common.Builds named pos le in
/-- Lemma 37.10: one program writes the circuits. -/
theorem system_circuit : ∃ᵈ (s : Tape.Source) (C : ℕ), SystemCircuit 𝒢 s.det C := by
  let := 𝒢.extra
  have := words.had
  let par (i : SystemPar) := (UnaryNumber.mk i.n, UnaryNumber.mk i.n', UnaryNumber.mk i.n'', UnaryNumber.mk i.d)
  let Γ := Tape.shown par (·.n)
  have short : PBd (Tape.bare SystemPar.n) fun i => leafCount (par i) :=
    (((PBd.const 4).mul .sz).add (.const 4)).of_le fun i => by
      change leafCount (_, _, _, _) ≤ 4 * i.n + 4
      size [show i.n' + i.n'' + i.d ≤ i.n by nlinarith [i.le]]
  have told : Poly Γ par := ⟨.inp, short.via id .sz⟩
  unpack told with hn hn' hn'' hd
  have small_L := Small.finPi hn'.bd (.finPi hn.bd (.zmod (.const 2)))
  have small_l₀ := Small.finPi hn'.bd (.zmod (.const 2))
  have small_v := Small.finPi hn.bd (.finPi hn''.bd (.zmod (.const 4)))
  have small_f₀ := Small.finPi hn''.bd (.zmod (.const 4))
  have fine : ((QCtx.of Γ).reg fun i => System i.n i.n' i.n'').Fine := (QCtx.Fine.of hn told.2).ext
    ((small_L.prod (small_l₀.prod (small_v.prod small_f₀))).of_leafCount_le fun _ s _ =>
      ⟨(s.L, s.l₀, s.v, s.f₀), by simp, le_rfl⟩)
  have circuit := (system.size fine.ok (.const True) hn hn' hn'' hd .var).oneWay (rev := False)
  have zero : Poly Γ fun i => (0 : V i.n) := .pi_zero (.fin hn) (.const 0)
  obtain ⟨s, C, built⟩ := QStg.exists_builds words short fine
    (U := fun i s => .seq (.map fun _ : Unit => 0) (s.circuit True i.d))
    (circuit.onZero (fine.ok.poly (zero.mk (zero.mk (.const 0)))))
  refine ⟨s, C, fun n n' n'' d pos le => ⟨built input%, fun s => s.r d,
    fun s y z => ?_, fun s y => ?_, fun μ => ?_⟩⟩
  · have state := flagged_iff.1 (system.state pos le s).2 y z
    rw [Staged.mat_map_seq]
    rwa [mulVec_single_one] at state
  · split_ifs with solution
    exacts [(system.bound pos le s y).1 solution, (system.bound pos le s y).2 solution]
  · have flag := system.flag pos le μ
    rwa [System.ex_random] at flag

include words in
attribute [local irreducible] fineReg in
/-- Lemma 34.2: one program writes the circuits. -/
theorem gaussian_circuit : ∃ᵈ (s : Tape.Source) (C : ℕ), GaussianCircuit 𝒢 s.det C := by
  let := 𝒢.extra
  have := words.had
  let Γ := Tape.shown KleinPar.told KleinPar.size
  have told : Poly Γ KleinPar.told := ⟨.inp, KleinPar.short.via id .sz⟩
  unpack told with hm hβ hε ha
  have ceil : PBd Γ fun i => ⌈i.aSq⌉₊ := PBd.sz.of_le fun _ => Nat.le_add_left ..
  have fine : ((QCtx.of Γ).reg fun i => KleinInput i.m i.β i.aSq i.ε).Fine :=
    (QCtx.Fine.of (hβ.un_add (.of_bd ha.rat_natCeil ceil)) told.2).ext (.of_le hβ.bd fun _ x _ => x.sizes.input)
  have input : Poly ((QCtx.of Γ).reg fun i => KleinInput i.m i.β i.aSq i.ε).all fun j => (j.2.1.G, j.2.1.sSq) :=
    Poly.var.of_enc fun _ => rfl
  have exponents : PolyU Γ fun i => kleinBits i.β := hβ.un_mul (hβ.un_add (.const (UnaryNumber.mk 4)))
  have width := PolyU.fineReg hm ha ceil hε exponents
  obtain ⟨staged, state⟩ := superposition_fine (rev := False) fine.ok hm ha ceil hε input.fst input.snd
    (fun j => ⟨j.2.1.posDef, j.1.ε_pos, j.1.ε_le, j.1.a_pos, j.1.a_large, j.2.1.wide⟩) hβ
    width (fun j => j.2.1.sizes.data) fun _ => le_rfl
  have zero := (Poly.words_zero hm width).mk (.fineAnc_zero hm ha ceil hε exponents)
  obtain ⟨s, C, built⟩ := QStg.exists_builds words KleinPar.short fine
    (U := fun i (x : KleinInput i.m i.β i.aSq i.ε) => .seq (.map fun _ : Unit => 0)
      (fineSuperposition i.aSq i.ε (kleinBits i.β) (fineReg i.m i.aSq i.ε (kleinBits i.β)) x.G x.sSq))
    (staged.onZero (fine.ok.poly zero))
  refine ⟨s, C, fun m β aSq ε _ ε_pos ε_le a_pos a_large => ?_⟩
  let i (x : KleinInput m β aSq ε) : KleinPar := .of x ε_pos ε_le a_pos a_large
  refine ⟨fun ⟨x⟩ => by simpa using built (i x) ⟨x⟩, fun x => ?_⟩
  obtain ⟨-, c, unit, near⟩ := state ⟨i x, x, trivial⟩
  rw [x.law_eq, mulVec_single_one] at near
  refine ⟨c, unit, ?_⟩
  rw [Staged.mat_map_seq]
  refine .of_gap_prod near Regev.Words.val_injective ?_
  simpa only [norm_mul, unit, one_mul, squareRootState] using (hasSum_norm_root_sq _).summable

/-! ## Theorem 34.3 -/

instance {r β R₁Sq} : Enc.Injective (CopyData r β R₁Sq) := ⟨by
  rintro ⟨G, B, Ω, v, v', _, _, _, _, _, _, _⟩ ⟨G₁, B₁, Ω₁, v₁, v₁', _, _, _, _, _, _, _⟩ e
  cases Enc.Injective.inj (a₁ := (G, B, Ω, v, v')) (a₂ := (G₁, B₁, Ω₁, v₁, v₁')) e
  rfl⟩

open scoped Pointwise in
/-- The hypotheses of Theorem 34.3 on the input hold for `L = ℤ`, `M = 8 ℤ`, `R₁ = 1`, `R_M = 1 / 8`. -/
example : ∃ β, Nonempty (CopyData 1 β 1) := by
  have indep {q : ℚ} (hq : q ≠ 0) : LinearIndependent ℚ fun _ _ : Fin 1 => q :=
    linearIndependent_unique_iff.2 fun e => hq (congrFun e 0)
  have short (q : ℚ) (i : Fin 1) : quad 1 ((bilin 1).gramSchmidt (fun _ _ : Fin 1 => q) i) = q ^ 2 := by
    rw [Subsingleton.elim i 0, LinearMap.BilinForm.gramSchmidt_eq]
    simp [← Finset.filter_gt_eq_Iio, quad_apply, sq, dotProduct]
  have le : .span ℤ (Set.range fun _ _ : Fin 1 => (8 : ℚ)) ≤ (4 : ℤ) • ℤ^1 := by
    rw [Submodule.span_le, Set.range_subset_iff]
    exact fun _ => (Submodule.mem_smul_pointwise_iff_exists ..).2 ⟨fun _ => 2, fun _ => ⟨2, rfl⟩, by ext; norm_num⟩
  have dual : (fun _ => 1 / 8) ∈ Pair.sharp 1 (.span ℤ (Set.range fun _ _ : Fin 1 => (8 : ℚ))) := by
    refine Pair.mem_sharp.2 fun x hx => ?_
    obtain ⟨z, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hx
    exact ⟨z 0, by simp [dotProduct, mul_left_comm (8 : ℚ)⁻¹]⟩
  exact ⟨_, ⟨⟨1, fun _ _ => 8, [], fun _ _ => 1, fun _ _ => 1 / 8, .one, indep (by norm_num), le, nofun,
    ⟨rfl, fun _ _ => ⟨1, rfl⟩, indep one_ne_zero, fun i => by rw [short]; simp⟩,
    ⟨1 / 8, by norm_num, ⟨rfl, fun _ => dual, indep (by norm_num), fun i => by rw [short]; simp⟩, by norm_num⟩,
    le_rfl⟩⟩⟩

/-- The parameters of Theorem 34.3. -/
derive_inputs CopyPar of (CopyCircuit 𝒢 _ _) at Common.Builds
  named one_le nine_le a_pos ε_pos ε_le bits_ε bits_a bits_R width number adding (le : r ≤ β) (a_le : aSq ≤ ν)

private theorem CopyPar.d_le (i : CopyPar) : i.d ≤ i.ν := by
  have growth : 1 ≤ exp (π * i.aSq / 32) := one_le_exp (by have := i.a_pos; positivity)
  have product : (8 * i.d * (i.r + 2 * i.d) : ℝ) ≤ i.ν := (le_mul_of_one_le_right (by positivity) growth).trans i.number
  have := i.nine_le
  norm_cast at product
  nlinarith

private theorem CopyData.data {r β d ν : ℕ} {aSq R₁Sq : ℚ} (x : CopyData r β R₁Sq) (one_le : 1 ≤ r) (nine_le : 9 ≤ d)
    (a_pos : 0 < aSq) (width : 64 / 15 * log (13 * r * √(r + 2 * d)) ≤ π * aSq)
    (number : 8 * d * (r + 2 * d) * exp (π * aSq / 32) ≤ ν) : x.input.Data x.frame'.choose d ν aSq R₁Sq :=
  have ⟨nonneg, frame', modulus⟩ := x.frame'.choose_spec
  { posDef := x.posDef, latL := isLattice_integerVectors
    latM := IsBasis.isLattice ⟨x.indep, rfl⟩ (by simp)
    basis := isBasis_integerVectors, basis' := ⟨x.indep, rfl⟩
    le := x.le, valid := x.valid, frame := x.frame, frame', one_le, RM_nonneg := nonneg
    nine_le, a_pos, modulus, width, number }

open Classical in
/-- On the strings that occur `Θ` is the state of the finite register, and it vanishes on the others. -/
private theorem CopyData.near {r β β' d ν R₁Sq aSq ε RM} {x : CopyData r β R₁Sq}
    (h : CopyInput x.input RM β' d ν aSq R₁Sq ε) {U} (part : Restricts id h.toReg (replicateCol Unit h.state) U)
    {c : ℂ} {δ : ℝ} (le : Quantum.knorm (h.state - c • h.ideal) ≤ δ) : StateNear id (U · ())
      (besideZero (c • x.classVector ν √(aSq * R₁Sq) √(aSq * R₁Sq * (r + 2 * d) / 3))) δ := by
  have inj := h.good.toStr_injective
  have strings : x.classVector ν √(aSq * R₁Sq) √(aSq * R₁Sq * (r + 2 * d) / 3) = Function.extend Scheme.Ok.toStr
      (classState x.G x.Ω √(aSq * R₁Sq : ℚ) (radius r d (aSq * R₁Sq)) (quot _ _) h.good.store) 0 := by
    rw [← Rat.cast_mul]
    exact h.good.data.classState_along (enc' := fun l => some (Scheme.string _ l)) inj fun l hl =>
      (congrArg Scheme.Ok.toStr (h.good.store_of_mem hl)).symm
  have circuit : (U · ()) ∘ h.toReg = h.state := funext fun t => part.eq t ()
  have ideal : besideZero (c • x.classVector ν √(aSq * R₁Sq) √(aSq * R₁Sq * (r + 2 * d) / 3)) ∘ h.toReg =
      c • h.ideal := by
    funext t
    simp only [Function.comp, besideZero, strings, CopyInput.toReg, Prod.map, inj.extend_apply, Scheme.Ok.ideal,
      tensorOfTwo_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    congr
  refine .of_knorm (circuit ▸ ideal ▸ le) part.tgt (part.out · ()) fun t off => ?_
  rw [besideZero, strings, Pi.smul_apply, Function.extend_apply', Pi.zero_apply, smul_zero, ite_self]
  rintro ⟨l, same⟩
  exact off ⟨(l, t.2), Prod.ext same rfl⟩

/-- The register of Theorem 34.3, written anew. -/
abbrev ClearedReg (r β ν : ℕ) (aSq ε : ℚ) : Type :=
  Cleared (Str r ν) (Samples ν r (copyWidth r β ν aSq ε) (CopyAnc r β ν aSq ε))

noncomputable instance {r β ν aSq ε} : Enc (ClearedReg r β ν aSq ε) :=
  @Cleared.written _ _ _ _ inferInstance inferInstance inferInstance

variable (𝒢) in
/-- The circuit of Theorem 34.3, followed by a step after which a basis state of the class state stands alone in the
output register. -/
@[expose] def ClearedCopy (P : Prog Empty Empty) (C : ℕ) : Prop :=
  ∀ (r β d ν : ℕ) (ε aSq R₁Sq : ℚ), 1 ≤ r → 9 ≤ d → 0 < aSq → 0 < ε → ε ≤ 1 / 2 → leafCount ε ≤ β → leafCount aSq ≤ β →
    leafCount R₁Sq ≤ β → 64 / 15 * log (13 * r * √(r + 2 * d)) ≤ π * aSq →
      8 * d * (r + 2 * d) * exp (π * aSq / 32) ≤ ν →
    ∃ β', let U (x : CopyData r β R₁Sq) := x.input.prep β' d ν aSq R₁Sq ε
      Common.Builds (B := fun _ => ClearedReg r β' ν aSq ε) 𝒢 P
        (UnaryNumber.mk r, UnaryNumber.mk β, UnaryNumber.mk ν, d, ε, aSq, R₁Sq) ((β + ν + 2) ^ C)
        (fun x => U x ⨾ .map id) ∧
      ∀ x, ∃ c : ℂ, ‖c‖ = 1 ∧ StateNear id ((U x).mat · ())
        (besideZero (c • x.classVector ν √(aSq * R₁Sq) √(aSq * R₁Sq * (r + 2 * d) / 3)))
        (√(8 * r * ν * exp (-d)) + ε)

include words in
private theorem exists_writers :
    (∃ᵈ (s : Tape.Source) (C : ℕ), CopyCircuit 𝒢 s.det C) ∧ ∃ (s : Tape.Source) (C : ℕ), ClearedCopy 𝒢 s.det C := by
  let := 𝒢.extra
  have := words.had
  let par (i : CopyPar) := (UnaryNumber.mk i.r, UnaryNumber.mk i.β, UnaryNumber.mk i.ν, i.d, i.ε, i.aSq, i.R₁Sq)
  let sz (i : CopyPar) := i.β + i.ν
  let X (i : CopyPar) := CopyData i.r i.β i.R₁Sq
  have short : PBd (Tape.bare sz) fun i => leafCount (par i) :=
    (((PBd.const 5).mul .sz).add (.const 4)).of_le fun i => by
      have digits : leafCount i.d ≤ 2 * i.ν + 1 := by size [i.d_le]
      have rank := i.le
      have error := i.bits_ε
      have width := i.bits_a
      have norm := i.bits_R
      change _ ≤ 5 * (i.β + i.ν) + 4
      simp only [par, leafCount_pair, leafCount_un]
      omega
  have told : Poly (Tape.shown par sz) par := ⟨.inp, short.via id .sz⟩
  unpack told with hr hβ hν hd hε ha hR
  have fine : ((QCtx.of (Tape.shown par sz)).reg X).Fine :=
    (QCtx.Fine.of (hβ.un_add hν) told.2).ext (.of_le hβ.bd fun _ x _ => x.bits)
  have data : Poly ((QCtx.of (Tape.shown par sz)).reg X).all fun j =>
      (j.2.1.G, j.2.1.B, j.2.1.Ω, j.2.1.v, j.2.1.v') := Poly.var.of_enc fun _ => rfl
  have units : Poly (Tape.shown par sz) fun i => fun k : Fin i.r => (Pi.single k 1 : Fin i.r → ℚ) := by poly
  have input : Poly ((QCtx.of (Tape.shown par sz)).reg X).all fun j => j.2.1.input :=
    (data.fst.mk ((fine.ok.poly units).mk data.snd)).of_enc fun _ => rfl
  obtain ⟨β', hβ', bits⟩ := fine.ok.exists_le (input.leafCount.add (fine.ok.pbd hβ.bd))
  have h (j : ((QCtx.of (Tape.shown par sz)).reg X).all.ι) :
      CopyInput j.2.1.input _ (β' j.1) j.1.d j.1.ν j.1.aSq j.1.R₁Sq j.1.ε :=
    have larger : j.1.β ≤ β' j.1 := (Nat.le_add_left ..).trans (bits j)
    ⟨j.2.1.data j.1.one_le j.1.nine_le j.1.a_pos j.1.width j.1.number, j.1.ε_pos, j.1.ε_le,
      (Nat.le_add_right ..).trans (bits j), j.1.bits_R.trans larger, j.1.bits_a.trans larger⟩
  obtain ⟨staged, state⟩ := copy_staged fine.ok hr hβ' hd hν ha hR hε input h
  have near (i : CopyPar) (x : X i) : ∃ c : ℂ, ‖c‖ = 1 ∧
      StateNear id ((x.input.prep (β' i) i.d i.ν i.aSq i.R₁Sq i.ε).mat · ()) (besideZero (c • x.classVector i.ν
        √(i.aSq * i.R₁Sq) √(i.aSq * i.R₁Sq * (i.r + 2 * i.d) / 3))) (√(8 * i.r * i.ν * exp (-i.d)) + i.ε) := by
    obtain ⟨part, c, unit, near⟩ := state ⟨i, x, trivial⟩
    exact ⟨c, unit, CopyData.near (h ⟨i, x, trivial⟩) part near⟩
  constructor
  · obtain ⟨s, C, built⟩ := QStg.exists_builds words short fine
      (U := fun i (x : X i) => x.input.prep (β' i) i.d i.ν i.aSq i.R₁Sq i.ε) staged
    obtain ⟨e, small⟩ := hβ'.bd.exists_le
    refine ⟨s, C + e, fun r β d ν ε aSq R₁Sq one_le nine_le a_pos ε_pos ε_le bits_ε bits_a bits_R width number => ?_⟩
    obtain none | ⟨⟨x⟩⟩ := isEmpty_or_nonempty (CopyData r β R₁Sq)
    · exact ⟨0, Nat.zero_le _, fun ⟨x⟩ => none.elim x, none.elim⟩
    have le : r ≤ β := (rows_le_leafCount x.G).trans (le_of_add_le_left x.bits)
    have a_le := (x.data one_le nine_le a_pos width number).le_number.2.2
    let i : CopyPar := input%
    have more : ((sz i : ℕ) + 2 : ℝ) ^ C ≤ (β + ν + 2) ^ (C + e) :=
      mod_cast Nat.pow_le_pow_right (by omega) le_self_add
    exact ⟨β' i, (small i).trans (Nat.pow_le_pow_right (Nat.succ_pos _) le_add_self),
      fun some => (built i some).mono more more fun _ => .imp_left (·.trans more), near i⟩
  have bounded := hν.bd.of_le fun i : CopyPar => Nat.ceil_le.2 i.a_le
  have error : Poly (Tape.shown par sz) fun i => i.ε / i.ν := by poly
  have exponents : PolyU (Tape.shown par sz) fun i => kleinBits (copyBits (β' i)) := by poly [kleinBits, copyBits]
  have width : PolyU (Tape.shown par sz) fun i => copyWidth i.r (β' i) i.ν i.aSq i.ε := by
    poly [copyWidth, PolyU.fineReg hr ha bounded error exponents]
  have coords : Poly (Tape.shown par sz) fun i => (0 : Fin i.r → ZMod (2 ^ copyWidth i.r (β' i) i.ν i.aSq i.ε)) := by
    poly
  have zero := Poly.pi_zero (.fin hν) (coords.mk (.fineAnc_zero hr ha bounded error exponents))
  obtain ⟨s, C, built⟩ := QStg.exists_builds words short fine (B := fun i _ => ClearedReg i.r (β' i) i.ν i.aSq i.ε)
    (U := fun i (x : X i) => x.input.prep (β' i) i.d i.ν i.aSq i.R₁Sq i.ε ⨾ .map id)
    (.cleared fine.ok staged (fine.ok.poly zero) (fun j => Cleared.hd_ne_nil j.1.one_le) id id)
  refine ⟨s, C, fun r β d ν ε aSq R₁Sq one_le nine_le a_pos ε_pos ε_le bits_ε bits_a bits_R width number => ?_⟩
  obtain none | ⟨⟨x⟩⟩ := isEmpty_or_nonempty (CopyData r β R₁Sq)
  · exact ⟨0, fun ⟨x⟩ => none.elim x, none.elim⟩
  have le : r ≤ β := (rows_le_leafCount x.G).trans (le_of_add_le_left x.bits)
  have a_le := (x.data one_le nine_le a_pos width number).le_number.2.2
  let i : CopyPar := input%
  exact ⟨β' i, mod_cast built i, near i⟩

include words in
/-- Theorem 34.3: one program writes the circuits. -/
theorem copy_circuit : ∃ᵈ (s : Tape.Source) (C : ℕ), CopyCircuit 𝒢 s.det C := (exists_writers words).1

include words in
theorem cleared_copy : ∃ (s : Tape.Source) (C : ℕ), ClearedCopy 𝒢 s.det C := (exists_writers words).2

end QL.Iso
