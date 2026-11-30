/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Levels.Theorem
import QL.P03.Transfer.Spans
import QL.Close.Short.FP
import QL.Witness.Inputs

/-! # Paper 3: Lemmas B.1 and 15.5, Proposition 15.6, Remarks 15.3 and 18.7 on the trusted machine -/

public section

namespace QL.P03

open P02 Machine

derive_inputs RootInput at MapsBy named pos _ in
/-- Lemma B.1 on the machine. -/
theorem exists_squareRoots : ∃ᵈ (s : Source) (C : ℕ), SquareRoots s.plain C := by
  have input := Poly.given (x := fun I : RootInput => (I.S, unary I.j))
  have brisk := brisk_cholText (S := fun _ => noInterface) (ans := fun _ => ⊤) input.fst.enum_of_matrix
    (PolyU.of_unary input.snd) input.fst RootInput.pos
  obtain ⟨s, C, H⟩ := brisk.exists_fp fun I => sure_cholText I.pos
  obtain ⟨⟨time, maps⟩, executes⟩ := H C le_rfl
  exact ⟨s, C, time, fun r S j pos one_le => ⟨executes input%, _, maps input%, chol_spec pos one_le⟩⟩

/-- The input of Lemma 15.5. -/
private structure ChainInput : Type where
  (l k : ℕ)
  μ : List ℕ
  rank_le : k ≤ μ.length

/-- Lemma 15.5 on the machine. -/
theorem exists_chains : ∃ᵈ (s : Source) (C : ℕ), Chains s.plain C := by
  let x (I : ChainInput) := (2 ^ I.l, I.k, I.μ)
  have input : Poly (.given x) x := .given
  have exponent : Poly (.given x) ChainInput.l :=
    ((Poly.const 2).nat_log input.fst).congr fun _ => Nat.log_pow one_lt_two _
  have rank : PolyU (.given x) ChainInput.k := .of_le input.snd.fst input.snd.snd.un_length ChainInput.rank_le
  obtain ⟨s, C, H⟩ := (brisk_chainText rank input.fst exponent input.snd.snd).exists_fp fun _ => sure_chainText
  obtain ⟨⟨time, maps⟩, executes⟩ := H C le_rfl
  refine ⟨s, C, time, fun l k μ one_le le sum => ?_⟩
  have rank_le : k ≤ μ.length := Nat.le_of_mul_le_mul_right (sum ▸ μ.sum_le_length_nsmul l le) one_le
  exact ⟨executes ⟨l, k, μ, rank_le⟩, _, maps ⟨l, k, μ, rank_le⟩, chain_spec le sum⟩

/-- The input of Proposition 15.6. -/
private structure PowerInput : Type where
  (N k l : ℕ)
  B : List (QVec N)
  T : ℚ
  fits : OverFits k (2 ^ l) l B T

/-- Proposition 15.6 on the machine. -/
theorem exists_overForPowers : ∃ᵈ (s : Source) (C : ℕ), OverForPowers s.plain C := by
  let x (I : PowerInput) := (I.k, 2 ^ I.l, unary I.N, I.B, I.T)
  have input : Poly (.given x) x := .given
  have modulus : Poly (.given x) fun I => 2 ^ I.l := input.snd.fst
  have dimension : PolyU (.given x) PowerInput.N := PolyU.of_unary input.snd.snd.fst
  have basis : Poly (.given x) PowerInput.B := input.snd.snd.snd.fst
  have scale : Poly (.given x) PowerInput.T := input.snd.snd.snd.snd
  have rank : PolyU (.given x) fun I => min I.k I.B.length := input.fst.un_min_right basis.un_length
  have exponent : PolyU (.given x) PowerInput.l :=
    ((Poly.const 2).un_log modulus).congr fun _ => congrArg _ (Nat.log_pow one_lt_two _)
  obtain ⟨s, C, H⟩ := (brisk_overText rank modulus exponent basis scale PowerInput.fits (fun _ => rfl)
    dimension).exists_fp fun _ => sure_overText
  obtain ⟨⟨time, maps⟩, executes⟩ := H C le_rfl
  refine ⟨s, C, time, fun N k l B T indep pos height area => ?_⟩
  let I : PowerInput := ⟨N, k, l, B, T, rfl, indep, pos, height, area⟩
  exact ⟨executes I, _, maps I, (I.fits.spec rfl).1⟩

/-- The input of Remark 18.7. -/
private structure ModulusInput : Type where
  (N k q : ℕ)
  B : List (QVec N)
  T : ℚ
  fits : ModFits k q B T

/-- Remark 18.7, first sentence, on the machine. -/
theorem exists_overForModuli : ∃ᵈ (s : Source) (C : ℕ), OverForModuli s.plain C := by
  let x (I : ModulusInput) := (I.k, I.q, unary I.N, I.B, I.T)
  have input : Poly (.given x) x := .given
  have rank : Poly (.given x) ModulusInput.k := input.fst
  have dimension : PolyU (.given x) ModulusInput.N := PolyU.of_unary input.snd.snd.fst
  have basis : Poly (.given x) ModulusInput.B := input.snd.snd.snd.fst
  have scale : Poly (.given x) ModulusInput.T := input.snd.snd.snd.snd
  have brisk := brisk_modText (S := fun _ => noInterface) (ans := fun _ => ⊤) dimension rank
    (by poly) input.snd.fst basis scale ModulusInput.fits fun _ => rfl
  obtain ⟨s, C, H⟩ := brisk.exists_fp fun _ => Alg.sure_val _
  obtain ⟨⟨time, maps⟩, executes⟩ := H C le_rfl
  refine ⟨s, C, time, fun N k q B T indep ne pos two_le height area => ?_⟩
  let I : ModulusInput := ⟨N, k, q, B, T, indep, ne, pos, two_pos.trans_le two_le, height, area⟩
  exact ⟨executes I, _, maps I, I.fits.spec rfl _ (brisk.halts I).out_val⟩

/-- The input of Remark 15.3. -/
private structure RankInput : Type where
  N : ℕ
  B : List (QVec N)
  (g g' T : ℚ)
  indep : Indep B

open QL.Common in
/-- Remark 15.3 on the machine. -/
theorem exists_notFullRank : ∃ᵈ s : Made, NotFullRank s.oalg := by
  let Γ := told (fun _ => 0) fun I : RankInput => (I.g, I.g', unary I.N, I.B, I.T)
  have input := (Poly.given : Poly Γ _).snd
  have dimension : PolyU Γ RankInput.N := PolyU.of_unary input.snd.snd.fst
  have basis : Poly Γ RankInput.B := input.snd.snd.snd.fst
  have scale : Poly Γ RankInput.T := input.snd.snd.snd.snd
  have factor : Poly Γ RankInput.g := input.fst
  have factor' : Poly Γ RankInput.g' := input.snd.fst
  have readable := readable_transBd factor factor'
  have brisk := Brisk.transVia (bd := fun I : RankInput => transBd I.g I.g') dimension (.un_const 7) basis scale
    readable.bound.bd RankInput.indep
  obtain ⟨s, carries⟩ := (Fast.of_brisk brisk readable).exists_oalg
  refine ⟨s, fun N B g g' T indep hg hg' pos => ?_⟩
  let I : RankInput := ⟨N, B, g, g', T, indep⟩
  refine ⟨(carries I).executes, fun t => ?_, fun A H 𝒪 h𝒪 hA hH => ?_⟩
  · exact ⟨area_chol indep (by norm_num) t, height_chol indep (by norm_num) t⟩
  refine (carries I).runs _ _ _ _ (fun | .inl _, _ | .inr _, _ => trivial) ?once
    fun μ hμ => hμ.le_pr (by norm_num) ?wins
  case once =>
    exact (wp_transVia_le (p := queryPrice) (y := 1) fun _ => le_rfl).trans_eq (by simp)
  case wins =>
    refine (nonsquare (solves_clip h𝒪) (mod_cast zero_le_one.trans hg) B T indep rfl pos hA hH).trans_eq ?_
    rw [sub_half, ENNReal.ofReal_div_of_pos two_pos]
    simp

end QL.P03
