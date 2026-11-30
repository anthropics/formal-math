/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Descent.Faster
public import QL.P01.Lemmas.Trusted.Machine.Towers
import QL.P01.Lemmas.LatticeOver

/-! # Remark 23.8 for Theorem A on the trusted machine -/

public section

namespace QL.Part3

open Machine ModuleLattices

variable (Λ : ModuleLattice)

private abbrev modLat : ModLat := ⟨Λ.query, Λ.valid, Λ.one_le_k⟩

private theorem mStar_pow_le {c e C : ℕ} (le : c * e ≤ C) :
    ModuleLattices.samplingRank c Λ.n Λ.k ^ e ≤ ModuleLattices.samplingRank C Λ.n Λ.k := by
  have exponent (j : ℕ) : c * j * e ≤ C * j := (mul_right_comm ..).trans_le (Nat.mul_le_mul_right j le)
  rw [ModuleLattices.samplingRank, mul_pow, ← pow_mul, ← pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.mul_pos two_pos Λ.one_le_n) (exponent _))
    (Nat.pow_le_pow_right two_pos (exponent _))

private theorem two_le_mStar : 2 ≤ ModuleLattices.samplingRank Const.CA Λ.n Λ.k :=
  ModuleLattices.two_le_mStar Const.CA_pos Λ.one_le_n Λ.one_le

private theorem asks_findTwo : Λ.findTwo.Asks ⊤
    (Sum.elim (OnInstance (ModuleLattices.samplingRank Const.CA Λ.n Λ.k)) fun q =>
      q.bits ≤ ModuleLattices.samplingRank Const.CA Λ.n Λ.k) :=
  Λ.query_k ▸ (findTwo_asks (modLat Λ)).bind fun _ _ => .pure

private theorem vegas_written (cs ca : ℕ) :
    Vegas ⟨ModuleLattice, fun Λ => enc Λ.data,
      fun Λ => ModuleLattices.samplingRank Const.CA Λ.n Λ.k * leafCount Λ.data⟩
      (fun Λ => both cs ca (halfLog Λ.n) (RankTwo.a0 (2 ^ halfLog Λ.n))) ModuleLattice.findTwo ⊤ 1 := by
  let Γ : Ctx :=
    ⟨ModuleLattice, fun Λ => enc Λ.data, fun Λ => ModuleLattices.samplingRank Const.CA Λ.n Λ.k * leafCount Λ.data⟩
  have hx : Poly Γ fun Λ => Λ.query := .filtQuery
    ⟨.inp, PBd.sz.of_le fun Λ => Nat.le_mul_of_pos_left _ (two_pos.trans_le (two_le_mStar Λ))⟩
  have hm : PBd Γ fun Λ => ModuleLattices.samplingRank Const.CA (modLat Λ).1.n (modLat Λ).1.k :=
    PBd.sz.of_le fun Λ => (congrArg _ Λ.query_k).trans_le (Nat.le_mul_of_pos_right _ (BinaryTree.size_pos _))
  exact ((vegas_findTwoLat (2 * cs) ca).le (Δ := Γ) (φ := modLat) (.of_two hx.1 hm hx.leafCount)).map (Q := ⊤)
    (.plain .var) fun _ _ _ => trivial

private theorem exists_found : ∃ᵈ e : ℕ, ∀ C ≥ e, ∀ Λ : ModuleLattice, Λ.findTwo.Sure ⊤ (Accepted C Λ) := by
  obtain ⟨e, out⟩ := exists_findTwo_out
  refine ⟨e, fun C he Λ => ?_⟩
  rintro _ ⟨r, o, rfl⟩
  obtain ⟨short, v⟩ := out (modLat Λ) _ Λ.leafCount_query_le r o
  exact ⟨(Λ.verify_plain v).hasFiltration, Λ.length_cert_le he short,
    (Λ.valid.verify_sure _ _).mono fun _ verdict => verdict.2 (Λ.verify_plain v)⟩

/-- The tree program `R` carries out Find over a rank-two oracle. -/
@[expose] def FindTwoRuns (R : BinaryTree) (cs ca A : ℕ) : Prop :=
  AllRunTwo (fun Λ => RankTwo.a0 (2 ^ halfLog Λ.n)) (fun Λ => ModuleLattices.samplingRank Const.CA Λ.n Λ.k)
    ModuleLattice.data
    ModuleLattice.findTwo R cs ca A

theorem exists_findTwoRuns (cs ca : ℕ) (short : ShortAnswers ca) : ∃ᵈ (R : BinaryTree) (A : ℕ), FindTwoRuns R cs ca A :=
  have ⟨R, A, runs⟩ := exists_allRunTwo (x := ModuleLattice.data) two_le_mStar (fun _ => isA0_a0 _) short
    (vegas_written cs ca)
  ⟨R, A, runs A le_rfl⟩

/-- The powers of `2N` are below `m_*`. -/
theorem pow_le_mStar (Λ : ModuleLattice) {s C : ℕ} (le : s ≤ C) :
    (2 * 2 ^ halfLog Λ.n) ^ s ≤ ModuleLattices.samplingRank C Λ.n Λ.k := by
  obtain ⟨a, degree⟩ := Λ.pow_two
  have half : 2 ^ halfLog Λ.n ≤ Λ.n := by
    have := Nat.two_pow_pos a
    rw [degree, two_pow_halfLog]
    omega
  have exponent : s ≤ C * Λ.k ^ 2 := le.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos Λ.one_le))
  calc (2 * 2 ^ halfLog Λ.n) ^ s ≤ (2 * Λ.n) ^ s := by gcongr
    _ ≤ (2 * Λ.n) ^ (C * Λ.k ^ 2) := Nat.pow_le_pow_right (degree ▸ by positivity) exponent
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

/-- Find makes a bounded number of rounds between two calls. -/
private theorem spaced_findTwo (Λ : ModuleLattice) : ∃ cnt r, Alg.Spaced ⊤ cnt r Λ.findTwo := by
  have part {k δ} (U : LatData (EN k) (Fin δ)) (A) (hA : A ∈ Echelon.proper δ) :
      ∃ r, Alg.Spaced ⊤ (Sum.elim Common.Proper ⊥) r (Approx.approx (U.modif A) (1 / 2 ^ k)) :=
    have ⟨_, _, rounds⟩ := Approx.approx_spaced (Γ := .of Unit) (U := fun _ => U.modif A) (η := fun _ => 1 / 2 ^ k)
      (.un_const _) (.un_const _) (.const _) (.const _) (fun _ => Echelon.parOk_of_mem hA) (.const _)
    ⟨_, rounds ()⟩
  choose! r rounds using part Λ.valid.overO
  refine ⟨Sum.elim Common.Proper ⊥, _,
    (Λ.valid.plain_overText.spaced_bind (.answer (R' := ((Echelon.proper _).map r).sum)
    (S' := approxSig _ _) (ans' := fun V => (Approx.approx V (1 / 2 ^ halfLog Λ.query.n)).Out ⊤)
    (.of_events (LatData.findCalls_events (C := Const.CR) ?_)) (fun _ _ _ => id) fun V o => ?_)).bind_pure⟩
  · rintro A hA o ⟨_, all, occurs⟩
    exact (Approx.approx_spec (Echelon.parOk_of_mem hA) _ o (all o occurs)).1
  · obtain ⟨A, hA, rfl⟩ := LatData.findCalls_input o
    exact (rounds A hA).mono (List.le_sum_of_mem (List.mem_map_of_mem hA))

/-- Remark 23.8 for Theorem A. ONE program for Find with a rank-two oracle executes `R`. -/
theorem exists_fasterFind (R : BinaryTree) :
    ∃ᵈ F : Tape.Source, ∀ {H c ca e p} {R' : Crypto.Prog Empty Empty}, IsHost H c →
    ShortAnswers ca → ca ≤ e → (∀ (Λ : ModuleLattice) β, bitSize Λ.data ≤ β →
      Rooms R' e Λ.data (Λ.findTwo.Out ⊤) ((ModuleLattices.samplingRank 1 Λ.n Λ.k * β) ^ p)) →
    ∀ cs, (∀ ca' ≥ ca, ∃ A, FindTwoRuns R cs ca' A) → ∃ C₁, ∀ C ≥ C₁, FasterFind H e R' F.oracle cs C := by
  obtain ⟨F, d, consults⟩ := exists_consults (x := ModuleLattice.data) R two_le_mStar (fun _ => isA0_a0 _)
    (fun Λ => (asks_findTwo Λ).mono fun
      | .inl _ => id
      | .inr _ => fun _ => trivial) spaced_findTwo
  refine ⟨F, fun {H c ca e p R'} host short he rooms cs runs => ?_⟩
  obtain ⟨A, run⟩ := runs ca le_rfl
  obtain ⟨l, length⟩ := exists_length_le
  obtain ⟨f, found⟩ := exists_found
  obtain ⟨s, sample⟩ := exists_short_query
  obtain ⟨a, texts, times, words, asked⟩ : ∃ a, R'.length + F.oracle.length ≤ a ∧ constFor d (cs + ca) 0 A ≤ a ∧
      p ≤ a ∧ l ≤ a := ⟨R'.length + F.oracle.length + constFor d (cs + ca) 0 A + p + l, by omega⟩
  have exponent : a + 2 ≤ hostExp c e cs a := le_hostExp
  refine ⟨hostExp c e cs a + 6 + Const.CA * (l + 1) + f + s, fun C hC => ⟨⟨_, host.1⟩, fun Λ β hβ => ?_⟩⟩
  intro m
  set m₀ := ModuleLattices.samplingRank Const.CA Λ.n Λ.k
  have power : m₀ ^ (l + 1) ≤ m := mStar_pow_le Λ (by omega)
  have large : 2 ≤ m₀ := two_le_mStar Λ
  have single : m₀ ≤ m := (Nat.le_self_pow l.succ_ne_zero _).trans power
  have two : 2 ≤ β := two_le_bitSize.trans hβ
  have left : m₀ ≤ m₀ * β := Nat.le_mul_of_pos_right _ (by omega)
  have larger : m₀ * β ≤ m * β := Nat.mul_le_mul_right _ single
  have lengths : 64 * (m₀ * β) ^ a ≤ (m * β) ^ C :=
    calc _ ≤ (m * β) ^ 6 * (m * β) ^ a :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 2 ≤ m * β) 6) (Nat.pow_le_pow_left larger a)
      _ ≤ _ := (pow_add ..).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have bits : (m₀ * β) ^ a ≤ (m * β) ^ C := le_trans (by omega) lengths
  have output : (ModuleLattices.samplingRank 1 Λ.n Λ.k * β) ^ p ≤ (m₀ * β) ^ a :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (mStar_mono Λ.one_le_n Const.CA_pos)) p).trans
      (Nat.pow_le_pow_right (two_pos.trans_le (large.trans left)) words)
  have planes : Λ.findTwo.Asks ⊤ (Sum.elim ⊤ (bitSize · ≤ m₀ ^ l)) := (asks_findTwo Λ).mono fun
    | .inl _ => fun _ => trivial
    | .inr q => fun h => (length _ q).trans (Nat.pow_le_pow_left h l)
  have fits : m₀ ^ l ≤ m := (Nat.pow_le_pow_right (by omega) l.le_succ).trans power
  have outer := (consults cs ca A a short run runs times Λ β _ hβ (found C (by omega) Λ)).mono le_rfl le_rfl
    planes.of_top le_rfl
  obtain ⟨q, brief⟩ := sample (halfLog Λ.n)
  replace brief : bitSize q ≤ m := brief.trans (pow_le_mStar Λ (by omega))
  refine ⟨outer.mono single bits (planes.of_top.mono fun | .inl _ => id | .inr _ => (le_trans · fits)) bits,
    fun B t one inner => ?_⟩
  have hosted := outer.host_pow host short he (rooms Λ β hβ) (fun _ => id) inner fits ⟨single, le_rfl⟩
    ⟨bits, Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) _⟩ (inner q brief).classical (by nlinarith)
    texts (hβ.trans (Nat.le_mul_of_pos_left _ (by omega))) ⟨output, le_rfl, le_rfl,
      (Nat.pow_le_pow_left left l).trans (Nat.pow_le_pow_right (by omega) asked)⟩
  exact mod_cast (hosted.imp fun _ out =>
    And.imp_right (le_trans · ((Nat.mul_le_mul_left _ output).trans lengths)) out).printed inner
      brief (large.trans left) larger (by omega) one

/-- PAPER. Remark 23.8, last sentence, for Theorem A: with a rank-two algorithm `B` that takes polynomially many steps,
the bound has no factor `2^(C log² 2n)`. -/
theorem FasterFind.poly [Apps] {H e R F B cs C} {Λ : ModuleLattice} {β j : ℕ} (h : FasterFind H e R F cs C)
    (hβ : bitSize Λ.data ≤ β) : let m := ModuleLattices.samplingRank C Λ.n Λ.k
    SolvesPlanes B cs (halfLog Λ.n) m m (m ^ C) (m ^ j : ℕ) →
      SolvesBySamples (H e R F B) cs Λ.data (fun o => Accepted C Λ o ∧ bitSize o ≤ (m * β) ^ C) m ((m * β) ^ C)
        ((m * β) ^ (C + j)) := fun inner =>
  ((h.2 Λ β hβ).2 B (ModuleLattices.samplingRank C Λ.n Λ.k ^ j : ℕ) (mod_cast Nat.pow_pos (mStar_pos Λ.one_le_n))
    inner).mono le_rfl
    le_rfl (pow_mul_pow_le_pow (two_pos.trans_le (two_le_bitSize.trans hβ)))

end QL.Part3
