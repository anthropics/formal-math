/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartOne
public import QLStatement.Base.Machine.Run
public import QLStatement.Base.Model.Quantum
public import QLStatement.Base.Registers.Distance
import QL.Papers.P01.Circuits
import QL.Papers.P01.Hiding
import QL.P01.Part1.Written.PrepState
import QL.LinAlg.Form.Integer
import QL.Host.Device.Formats
import QL.Quantum.Built.Applied
import QL.Papers.P01.Hermite
public import PaperDetails.Common.Forms
public import QLStatement.Base.Data.Enc

/-! # Paper 1: Proposition 3.8 in its minimal form -/

public section

namespace QL.P01

open Crypto Matrix Real Sieve IntLat

variable {r ν κ β : ℕ} {G X : Square r} {R : ℚ} {s sStar : ℝ}

private def IsSummandsInput.data (h : IsSummandsInput G X β R) : UnitsData r β R :=
  ⟨G, X, (leafCount_le_length_bitsOf _).trans h.1, h.2.1.posDef, h.2.2.1,
    fun i => (h.2.1.posDef.bilin_ofDual ..).ge.trans (h.2.2.2 i)⟩

private theorem writesClasses (hG : Matrix.PosDef G) : WritesClasses G κ Cls.rep :=
  have indep := linearIndependent_modulus (κ := κ) hG
  ⟨_, _, (isHNF_hnf indep), (isUnit_iff_isUnit_det _).2 (isUnit_det_hnfTransform indep),
    (hnfTransform_mul indep).symm, fun a => ⟨Cls.mk_rep hG a, Cls.rep_mem hG a⟩⟩

/-- The code of the classes is determined by `G` and `κ`: it is no advice. -/
theorem existsUnique_writesClasses (hG : IsGramMatrix G) : ∃! code, WritesClasses G κ code := by
  replace hG := hG.posDef
  refine ⟨_, writesClasses hG, fun code ⟨T, U, hermite, unit, factors, reduced⟩ => funext fun a => ?_⟩
  obtain rfl : hnf ((2 : ℤ) ^ κ • G) = T :=
    factors ▸ (hnf_mul ((isUnit_iff_isUnit_det _).1 unit) (hermite)).1
  exact (existsUnique_rep hG a).unique (reduced a).symm ⟨Cls.rep_mem hG a, Cls.mk_rep hG a⟩

/-- The string of a basis state. -/
private noncomputable def spell (l : BasisState G κ ν) : Pair.Str r ν := (Cls.rep ∘ l.1, l.2.1, [], l.2.2)

private theorem spell_injective (hG : Matrix.PosDef G) : (spell : BasisState G κ ν → _).Injective := fun _ _ same =>
  Prod.ext (funext fun i => (Cls.mk_rep hG _).symm.trans
      ((congrArg (Submodule.Quotient.mk <| ·.1 i) same).trans (Cls.mk_rep hG _)))
    (Prod.ext (congrArg (·.2.1) same) (congrArg (·.2.2.2) same))

private theorem classVector_eq_spell (hG : Matrix.PosDef G)
    (data : Pair.ClassData (Pair.dualLat G) (ratM G) s sStar r ν) (z) :
    classVector G κ s sStar ν z = z.elim 0 (spell.extend (classState G κ ν s sStar) 0) := by
  classical
  have inj := (Option.some_injective _).comp (spell_injective (κ := κ) (ν := ν) hG)
  rw [classVector_eq hG, Sieve.classState, data.classState_along inj (enc := stored)
    (enc' := fun l => some (fun i => (l.cls i).rep, l.gram, l.grams, l.hnf)) fun l mem =>
      mem.elim fun _ h => congrArg (fun g => some (_, _, g, _)) (h.2.2.1.trans List.map_nil), ← Sieve.classState,
    ← classState_eq hG]
  obtain _ | z := z
  · exact Function.extend_apply' _ _ _ nofun
  by_cases occurs : ∃ l : BasisState G κ ν, spell l = z
  · obtain ⟨l, rfl⟩ := occurs
    exact (inj.extend_apply _ _ l).trans ((spell_injective hG).extend_apply _ _ l).symm
  · exact (Function.extend_apply' _ _ _ fun ⟨l, e⟩ => occurs ⟨l, Option.some.inj e⟩).trans
      (Function.extend_apply' _ (0 : Pair.Str r ν → ℂ) _ occurs).symm

private theorem innerProduct_extend {A B : Type} {f : A → B} (inj : f.Injective) (Φ : A → ℂ) (Ψ : B → ℂ) :
    innerProduct (f.extend Φ 0) Ψ = innerProduct Φ (Ψ ∘ f) := by
  rw [innerProduct, innerProduct, ← finsum_mem_inter_support_eq' (s := Set.range f) (t := Set.univ) _ (by
    intro b ne
    simp only [Set.mem_univ, iff_true]
    by_contra off
    exact ne (by simp [Function.extend_apply' _ _ _ off])) |>.trans (finsum_mem_univ _), finsum_mem_range inj]
  simp only [inj.extend_apply, Function.comp]

theorem proposition_3_8 : Proposition_3_8 := fun 𝒢 elementary => by
  obtain ⟨_, words⟩ := elementary.exists_worded
  obtain ⟨P, C, builds⟩ := cleared_prep words
  obtain ⟨_, _, states⟩ := prep_circuit words
  refine ⟨P.det, C, fun r β R d κ ε hr hR pos half bits hd hκ ⟨_, _, first⟩ => ?_⟩
  replace bits := (leafCount_le_length_bitsOf _).trans bits
  replace builds := builds r β R d κ ε hr hR pos half bits hd hκ
  have near := (states r β R d κ ε hr hR pos half bits hd hκ).2
  refine (builds ⟨first.data⟩).mono le_rfl le_rfl fun 𝒞 ⟨_, applies⟩ => ⟨applies.1, applies.2.1,
    fun G X ok => ⟨applies.2.2.1 ok.data, _, writesClasses ok.2.1.posDef, ?_⟩⟩
  have form := ok.2.1.posDef
  obtain ⟨F, reached, state⟩ := Consistency.applies_mulVec applies ok.data ()
  rw [join_unit] at state
  have : Enc.Injective (ClearedReg r β d ε) := Cleared.injective (Cleared.hd_ne_nil hr)
  erw [Staged.mat_seq_map_id] at reached state
  have data : Pair.ClassData (Pair.dualLat G) (ratM G) √(d * R) √(d * R * (r + 2 * d) / 3) r (4 * r * d) := by
    simpa [Pair.radius] using classData form hr hR ok.data.short hd
  obtain ⟨k, rfl, hk⟩ : ∃ k, κ = k + 1 ∧ 1 ≤ k := by
    have nine : (9 : ℚ) ≤ d := mod_cast nine_le hd
    rcases κ with _ | _ | k
    exacts [absurd hκ (by nlinarith), absurd hκ (by norm_num; nlinarith), ⟨k + 1, rfl, by omega⟩]
  have unit := (theorem_3_5 r G k _ _ _ ok.2.1 hk data.le_ν data.s_pos data.sStar_pos
    (top_unique (data.span.ge.trans (Submodule.span_mono fun y ⟨mem, short⟩ =>
      have ⟨n, e⟩ := (range_ofDual form).ge mem; ⟨n, (e ▸ short :), e⟩)))).2.2.1
  have inj := spell_injective (κ := k + 1) (ν := 4 * r * d) form
  have bound := le_norm_innerProduct (fun z ne => (reached z ne).1)
    (sum_normSq (Z := ClearedReg r β d ε) reached state)
    ((innerProduct_extend inj ..).trans (by rw [Function.extend_comp inj]; exact unit)) (classVector_eq_spell form data)
    norm_one (by rw [one_smul]; exact near ok.data)
  rw [innerProduct_extend inj] at bound
  push_cast
  refine bound.trans_eq (congrArg norm (congrArg (innerProduct _) (funext fun l => ?_)))
  have written : enc (α := ClearedReg r β d ε) (some (spell l), 0) = enc (Cls.rep ∘ l.1, l.2) :=
    (Cleared.enc_some rfl).trans rfl
  exact (finalAmplitude_eq (Z := ClearedReg r β d ε) reached state (some (spell l), 0)).symm.trans
    (congrArg (finalAmplitude 𝒞 _) (congrArg (bitsOf (α := BinaryTree)) written))

/-- There are inputs: `ℤ` with its basis. -/
example : ∃ β, IsSummandsInput (1 : Square 1) 1 β 2 :=
  ⟨_, le_rfl, by simpa [IsGramMatrix] using PosDef.one, by simp, fun i => by
    rw [Subsingleton.elim i 0]
    simp [form, dualVector, dotProduct]⟩

end QL.P01
