/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Tables
public import QL.P01.PartOneEnd
import QL.Algo.Lattice.Given.Basic
import QL.Algo.Lattice.Given.Sizes
import QL.Host.Rounds.Stretches
import QL.Machine.Runs.Halting
import QL.Data.Sizes.Rules
import QL.Data.ZModule.Vectors
import QL.P01.Part1.Inputs
import QL.P01.Part1.Intro.Programs
import QL.Data.Read.Spells

/-! # The algorithms of Theorems 1.1 and 5.2 on tables of machine words -/

public section

namespace QL

open LinearMap.BilinForm (mem_perp)
open Matrix Alg Long Sieve Sampler MLWE
open Crypto (toWords Prog)
open scoped Function

namespace IntLat

section
variable {m : ℕ} {G : Matrix (Fin m) (Fin m) ℤ} {P : Submodule ℤ (Fin m → ℤ)}

/-! ## Lists of sublattices in blocks -/

theorem padded_of_lt {i : Fin m} (hi : i < Module.finrank ℤ P) : padded P i = hnfOf P ⟨i, hi⟩ :=
  (List.getD_eq_getElem _ _ (by simpa using hi)).trans (List.getElem_ofFn ..)

theorem padded_of_le {i : Fin m} (hi : Module.finrank ℤ P ≤ i) : padded P i = 0 :=
  List.getD_eq_default _ _ (by simpa using hi)

theorem span_padded (P : Submodule ℤ (Fin m → ℤ)) : Submodule.span ℤ (Set.range (padded P)) = P := by
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)) ?_
  · rcases lt_or_ge (i : ℕ) (Module.finrank ℤ P) with hi | hi
    · exact padded_of_lt hi ▸ (rowSpan_basisOf P).le (mem_spannedLattice_self _ _)
    · exact padded_of_le hi ▸ zero_mem P
  · refine (rowSpan_basisOf P).ge.trans (spannedLattice_le.2 fun i => Submodule.subset_span ?_)
    exact ⟨⟨i, i.2.trans_le (finrank_le_dim P)⟩, padded_of_lt i.2⟩

private theorem isPaddedHNF_padded (P : Submodule ℤ (Fin m → ℤ)) : IsPaddedHNF (padded P) := by
  obtain ⟨pivot, h⟩ : ∃ j, IsHNFWith (hnfOf P) j := (hnfBasis_spec rfl).1.exists_with
  refine ⟨Module.finrank ℤ P, fun i => if hi : i < Module.finrank ℤ P then pivot ⟨i, hi⟩ else i,
    fun _ => padded_of_le, fun i hi => ?_⟩
  simp only [dite_eq_left hi, padded_of_lt hi]
  refine ⟨h.zero _, h.pos _, fun k hk => ?_⟩
  have hk' : k < Module.finrank ℤ P := lt_trans hk hi
  rw [dite_eq_left hk', padded_of_lt hk']
  exact ⟨h.mono hk, h.above ⟨i, hi⟩ ⟨k, hk'⟩ hk⟩

variable {κ : ℕ} {y : MatrixInMemory κ (m * m) m} {l : List (Submodule ℤ (Fin m → ℤ))}

private theorem block_eq (e : y.mat = blocks l) (j : Fin m) : block y j = padded (l.getD j ⊥) :=
  (congrArg (blockAt · j) e).trans (blockAt_of (fun j => padded (l.getD j ⊥)) j)

private theorem member_eq (e : y.mat = blocks l) (j : Fin m) :
    member y j = l.getD j ⊥ := by rw [member, block_eq e, span_padded]

private theorem getD_le_perp (h : UnitsOk G l) {j k : ℕ} (lt : j < k) : l.getD k ⊥ ≤ G.bilin.perp (l.getD j ⊥) := by
  rcases lt_or_ge k l.length with hk | hk
  · rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (lt.trans hk)]
    exact List.pairwise_iff_getElem.1 h.pairwise j k _ hk lt
  · exact List.getD_eq_default _ _ hk ▸ bot_le

private theorem isSummandTable (hG : Matrix.PosDef G) (e : y.mat = blocks l) (h : UnitsOk G l) :
    IsSummandTable G y := by
  have isUnitSummand_getD (j : Fin m) : IntLat.IsUnimodularSummand G (l.getD j ⊥) := by
    rcases lt_or_ge (j : ℕ) l.length with hj | hj
    · exact List.getD_eq_getElem _ _ hj ▸ (h.mem _ (List.getElem_mem hj)).2
    · rw [List.getD_eq_default _ _ hj]
      simp [IntLat.IsUnimodularSummand, LinearMap.BilinForm.IsSummand, IntLat.IsSelfDual,
        LinearMap.BilinForm.IsUnimodular, SetLike.ext_iff, LinearMap.BilinForm.mem_dualLattice, linearSpan, mem_perp,
        eq_comm (a := (0 : ℚ))]
  simp only [IsSummandTable, member_eq e, bilin_map, eq_intCast, Int.cast_eq_zero]
  refine ⟨isUnitSummand_getD, fun j k ne u hu v hv => ?_⟩
  rcases ne.lt_or_gt with lt | lt
  · exact getD_le_perp h lt hv u hu
  · exact (hG.isSymm.bilin_comm ..).trans (getD_le_perp h lt hu v hv)

private theorem isComplete (hG : Matrix.PosDef G) (e : y.mat = blocks l) (h : UnitsOk G l) (all : UnitsAll G l) :
    IsComplete G y := by
  intro P
  simp only [member_eq e, ← all P]
  constructor
  · rintro ⟨ne, j, rfl⟩
    have hj : j < l.length := not_le.1 fun hj => ne (List.getD_eq_default _ _ hj)
    exact List.getD_eq_getElem _ _ hj ▸ List.getElem_mem hj
  · intro hP
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hP
    have le : l.length ≤ m := by simpa using h.length_le_card hG
    exact ⟨(h.mem _ hP).1, ⟨j, hj.trans_le le⟩, List.getD_eq_getElem _ _ hj⟩

/-! ## Sorted lists -/

/-- The bits that are written for the value of a word are the bits of the word. -/
private theorem getElem?_intBits_toInt (x : BitVec (64 * κ)) {t : ℕ} (ht : t < 64 * κ) :
    (intBits κ x.toInt)[t]? = some (x.getLsbD t) := by
  rw [intBits, List.getElem?_map, List.getElem?_range ht]
  conv_rhs => rw [← BitVec.ofInt_toInt (x := x)]
  simp [BitVec.ofInt, BitVec.getLsbD]

/-- The bit `t` of the entry `(a, b)` of a square matrix that is written row by row. -/
private theorem getElem?_rowsBits (A : Fin m → Fin m → ℤ) (a b : Fin m) {t : ℕ} (ht : t < 64 * κ) :
    (rowsBits κ (List.ofFn A))[64 * κ * (b + m * a) + t]? = (intBits κ (A a b))[t]? := by
  have in_row : 64 * κ * b + t < 64 * κ * m := by nlinarith [b.2]
  have index : 64 * κ * (b + m * a) + t = 64 * κ * m * a + (64 * κ * b + t) := by ring
  rw [index, rowsBits, getElem?_flatMap (k := 64 * κ * m) (by simp [intBits, Nat.mul_comm]) in_row]
  simp [getElem?_flatMap (k := 64 * κ) (f := fun j => intBits κ (A a j)) (by simp [intBits]) ht]

private theorem blockBits_eq (j : Fin m) : blockBits y j = rowsBits κ (List.ofFn (block y j).row) := by
  have length (A : Fin m → Fin m → ℤ) : (rowsBits κ (List.ofFn A)).length = 64 * κ * (m * m) := by
    simp [rowsBits, intBits, Function.comp_def]
    ring
  refine List.ext_getElem? fun n => ?_
  rcases lt_or_ge n (64 * κ * (m * m)) with hn | hn
  · have pos : 0 < 64 * κ := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hn)
    obtain ⟨⟨a, b⟩, entry⟩ := finProdFinEquiv.surjective ⟨n / (64 * κ), Nat.div_lt_of_lt_mul hn⟩
    have ht : n % (64 * κ) < 64 * κ := Nat.mod_lt _ pos
    have split : n = 64 * κ * (b + m * a) + n % (64 * κ) := by
      rw [show b + m * a = n / (64 * κ) from congrArg Fin.val entry, Nat.div_add_mod]
    have place : matrixBits κ m m * j + n =
        Crypto.wordBits * κ * (finProdFinEquiv (finProdFinEquiv (j, a), b) : ℕ) + n % (64 * κ) := by
      conv_lhs => rw [split]
      simp [Crypto.wordBits]
      ring
    conv_rhs => rw [split, getElem?_rowsBits _ a b ht]
    refine .trans ?_ (getElem?_intBits_toInt _ ht).symm
    rw [blockBits, List.getElem?_ofFn, dite_eq_left hn, place]
    simp only [Crypto.blocks, BitVec.getLsbD_extractLsb', Crypto.wordBits, ht, decide_true, Bool.true_and]
  · rw [List.getElem?_eq_none (by simpa [blockBits] using hn), List.getElem?_eq_none ((length _).trans_le hn)]

private theorem isHermiteList (hG : Matrix.PosDef G) (e : y.mat = blocks l) (ok : UnitsOk G l) (sorted : IsSorted l) :
    IsHermiteList G y := by
  have fits P (hP : P ∈ l) i j : FitsWords κ (padded P i j) := by
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hP
    have le : l.length ≤ m := by simpa using ok.length_le_card hG
    rw [← List.getD_eq_getElem _ ⊥ hn, ← block_eq e ⟨n, hn.trans_le le⟩]
    exact ⟨BitVec.le_two_mul_toInt, BitVec.two_mul_toInt_lt⟩
  have zero (j : Fin m) : block y j = 0 ↔ l.getD j ⊥ = ⊥ := by
    rw [← member_eq e, member, Submodule.span_eq_bot]
    exact funext_iff.trans (Set.forall_mem_range (p := (· = 0))).symm
  have bits (j : Fin m) : blockBits y j = latBits κ (l.getD j ⊥) := by rw [blockBits_eq, block_eq e, latBits]
  refine ⟨isSummandTable hG e ok, fun j => block_eq e j ▸ isPaddedHNF_padded _, fun j k lt ne => ?_⟩
  have hk : k < l.length := not_le.1 fun hk => ne ((zero k).2 (List.getD_eq_default _ _ hk))
  have hj : j < l.length := lt_trans lt hk
  rw [Ne, zero, bits, bits, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk]
  exact ⟨(ok.mem _ (List.getElem_mem _)).1, List.pairwise_iff_getElem.1 (sorted κ fits) j k hj hk lt⟩

end

end IntLat

/-! ## Polynomial time -/

namespace Poly

open IntLat

@[poly] private theorem blocks {Γ : Ctx} {m : Γ.ι → ℕ} {l : ∀ i, List (Submodule ℤ (Fin (m i) → ℤ))} (hm : PolyU Γ m)
    (hl : Poly Γ l) : Poly Γ fun i => blocks (l i) := by
  have low : Low Γ fun i => IntLat.blocks (l i) := .of_int hl.leafCount fun i p c => by
    rw [IntLat.blocks, of_apply]
    rcases lt_or_ge (p.divNat : ℕ) (l i).length with inside | outside
    · rw [List.getD_eq_getElem _ _ inside]
      exact (abs_padded_le ..).trans (pow_le_pow_right₀ one_le_two (leafCount_le_of_mem (List.getElem_mem inside)))
    · rw [List.getD_eq_default _ _ outside, padded_of_le (by simp)]
      simp
  poly [IntLat.blocks]

end Poly

namespace IntLat

/-! ## The programs -/

/-- Two matrices and a number. -/
private theorem reads_head {Γ : Ctx} {m κ : Γ.ι → ℕ} {G X : ∀ i, MatrixInMemory (κ i) (m i) (m i)}
    {ε : ∀ i, RatWord (κ i) 1 1} (hκ : PolyU Γ κ) (hm : PolyU Γ m)
    (h : Long.Reads Γ fun i => toWords (G i) ++ toWords (X i) ++ (ε i).words) :
    Poly Γ (fun i => (G i).mat) ∧ Poly Γ (fun i => (X i).mat) ∧ Poly Γ fun i => (ε i).mat 0 0 := by
  obtain ⟨h, hε⟩ := h.num hκ
  obtain ⟨h, hX⟩ := h.mat hκ hm hm
  exact ⟨h.ints hκ hm hm, hX, hε⟩

section
variable {Γ : Ctx} {ps : Γ.ι → List ℕ} {input : Γ.ι → List Crypto.Word} (o : Opens Γ ps input) {S : Γ.ι → ℝ}
include o

/-- ONE program executes a circuit that returns lists of summands, complete with probability at least `1 - ε`. -/
private theorem exists_writesList {α : Type} [Enc α] [Enc.Injective α] {ok : α → ℕ → Prop} {norm : Par ok → ℚ}
    {N : Par ok → ℕ} {R : ∀ i, UnitsData i.r i.β (norm i) → Trial (List (Submodule ℤ (Fin i.r → ℤ)))}
    (circuit : CTrial (holding fun i => UnitsData i.r i.β (norm i)) N N fun j => R j.1 j.2.1) {par : Γ.ι → Par ok}
    (hr : PolyU Γ fun i => (par i).r) (hβ : PolyU Γ fun i => (par i).β) (hp : Poly Γ fun i => (par i).p)
    {x : ∀ i, UnitsData (par i).r (par i).β (norm (par i))} (hx : Poly Γ fun i => ((x i).G, (x i).W))
    (size : Gauge Γ (fun i => N (par i) + 1) S (Eq on par)) {μ : ∀ i, PMF (List (Submodule ℤ (Fin (par i).r → ℤ)))}
    (law : ∀ i, (R (par i) (x i)).HasLaw (μ i)) (summands : ∀ i, ∀ l ∈ (μ i).support, UnitsOk (x i).G l)
    (sorted : ∀ i, ∀ l ∈ (μ i).support, IsSorted l) {ε : Γ.ι → ℚ}
    (all : ∀ i, 1 - (ε i : ℝ) ≤ (μ i).prob {l | UnitsAll (x i).G l}) :
    ∃ᵈ (P : Source) (C : ℕ) (e : ℕ), ∃ plans, ∀ i, WritesOnInput P.prog (ps i) (input i) (Γ.sz i ^ e) plans
      ((InputTrial.of (UnaryNumber.mk (par i).r, UnaryNumber.mk (par i).β, (par i).p) (R (par i)) (x i)).map blocks) ∧
      ∀ C' ≥ C, ∀ sure : MatrixInMemory (Γ.sz i ^ e) ((par i).r * (par i).r) (par i).r → Prop,
        (∀ y, IsHermiteList (x i).G y → sure y) → MonteCarlo P.prog (ps i) (input i) (S i * Γ.sz i ^ C')
          (S i * Γ.sz i ^ C') (ε i) sure (IsComplete (x i).G) := by
  obtain ⟨P, C, e, H⟩ := exists_writesOnInput (R := R) circuit (PolyDec.intSub poly_ranked.1.weaken).list hr hβ hp
    (x := x) (hx.of_enc fun _ => rfl) o size law
    (.fixed (w := fun _ => blocks) (hr.un_mul hr) hr (.blocks hr.weaken .var))
  refine ⟨P, C, e, H.imp fun _ H i => ?_⟩
  obtain ⟨runs, within⟩ := H i
  refine ⟨runs, fun C' hC sure hs => (within C' hC).mono le_rfl le_rfl fun _ law => ⟨?_, (all i).trans ?_⟩⟩
  · exact law.eq_one fun l hl y spells => hs y (isHermiteList (x i).form spells (summands i l hl) (sorted i l hl))
  · exact law.pr_le fun l complete hl _ spells => isComplete (x i).form spells (summands i l hl) complete

end

/-- The inputs of Theorem 5.2. -/
private structure UnitsInp : Type where
  (r κ : ℕ)
  (G X : MatrixInMemory κ r r)
  R : RatWord κ 1 1
  hr : 1 ≤ r
  hκ : 1 ≤ κ
  form : Matrix.PosDef G.mat
  two : 2 ≤ R.mat 0 0
  short : IsShortDual G.mat X.mat (R.mat 0 0)

private abbrev UnitsInp.words (p : UnitsInp) : List Crypto.Word := toWords p.G ++ toWords p.X ++ p.R.words

/-- The bound `β` of the circuit of Theorem 5.2. -/
private abbrev UnitsInp.bound (p : UnitsInp) : ℕ := leafCount (p.G.mat, p.X.mat, p.R.mat 0 0) + p.r

private def UnitsInp.par (p : UnitsInp) : Par fun (R : ℚ) β => 2 ≤ R ∧ leafCount R ≤ β :=
  have bits : leafCount (p.R.mat 0 0) ≤ p.bound := by simp [bound, leafCount]; omega
  ⟨p.r, p.bound, p.R.mat 0 0, p.hr, Nat.le_add_left .., by omega, p.two, bits⟩

private def UnitsInp.data (p : UnitsInp) : UnitsData p.r p.bound (p.R.mat 0 0) :=
  ⟨p.G.mat, p.X.mat, by simp [bound, leafCount]; omega, p.form, p.short⟩

/-- The circuit of Theorem 5.2 is run on tables of words. -/
theorem exists_unitsOnTables : ∃ᵈ (P : Source) (C : ℕ) (e : ℕ), UnitsOnTables P.prog C e := by
  obtain ⟨o, hr, hκ, input⟩ := opens_pair UnitsInp.words (·.hr) (·.hκ)
  obtain ⟨hG, hX, hR⟩ := reads_head hκ hr input
  obtain ⟨rank, bound, norm⟩ := poly_ranked (ok := fun (R : ℚ) β => 2 ≤ R ∧ leafCount R ≤ β)
  let X (i : Par fun (R : ℚ) β => 2 ≤ R ∧ leafCount R ≤ β) := UnitsData i.r i.β i.p
  have held : Poly (holding X).all fun j => (j.2.1.G, j.2.1.W) := Poly.var.of_enc fun _ => rfl
  have circuit := units_spec.size (fine_holding (X := X) fun _ x => x.bits) rank bound norm held.fst held.snd
    fun j => j.2.1.input j.1.one_le j.1.le j.1.ok.1 j.1.ok.2
  have valid (p : UnitsInp) := p.data.input p.hr p.par.le p.two p.par.ok.2
  obtain ⟨P, C, e, H⟩ := exists_writesList o (N := fun i => parN i.r i.p)
    (R := fun i x => unitsTrial i.β i.p x.G x.W) circuit (par := UnitsInp.par) hr
    ((hG.mk (hX.mk hR)).un_leafCount.un_add hr) hR (x := UnitsInp.data) (hG.mk hX)
    (gauge_copies hr hR (·.hr) _ fun _ _ => congrArg fun i : Par _ => (i.r, i.p))
    (fun p => units_spec.law (valid p)) (fun p => units_spec.summands (valid p)) (fun p => units_spec.sorted (valid p))
    (ε := fun _ => 1 / 4) fun p => le_of_eq_of_le (by norm_num) (units_spec.complete (valid p))
  refine ⟨P, C, e, H.imp fun _ H r κ hr hκ G X R form two short => ?_⟩
  let p : UnitsInp := ⟨r, κ, G, X, R, hr, hκ, form, two, short⟩
  exact ⟨⟨_, ⟨p.data, rfl, rfl⟩, (H p).1⟩, (H p).2 C le_rfl _ fun _ => id⟩

/-- The algorithm of Theorem 1.1 is run on tables of words. -/
theorem exists_rotationsOnTables :
    ∃ᵈ (P : Resumed) (C : ℕ) (e : ℕ), ∀ N, Allows C N → RotationsOnTables P.prog N e := by
  obtain ⟨t, ht⟩ := exists_server
  obtain ⟨u, hu⟩ := exists_unitServer
  obtain ⟨P, C, e, τ, H⟩ := exists_writesGram (good := fun G U => IsUnit U ∧ Uᵀ * G * U = 1)
    (N := fun m => parN (m + 1) (145 * m ^ 2) + 1 + (parN m (144 * m ^ 2) + 1))
    (fun hm pos blind => (gauge_copies_decoder hm _ blind).add (gauge_copies_units hm pos _ blind)) (timed_frame ht hu)
    fun hm hG => sure_frame hu hm hG ht
  exact ⟨P, C, e, fun N allows => (τ.exists_books (answersOn_frame ht hu)).imp fun _ runs m κ hm hκ G rot =>
    (H N allows m κ hm hκ G rot).imp_left (runs ·)⟩

/-! ## Vectors of norm one -/

/-- The Hermite normal form of a basis of `ℤ u` has the row `±u`. -/
private theorem IsPaddedHNF.exists_row_eq {m : ℕ} {u : Fin m → ℤ} {T : Matrix (Fin m) (Fin m) ℤ} (h : IsPaddedHNF T)
    (ne : u ≠ 0) (span_eq : Submodule.span ℤ (Set.range T) = .span ℤ {u}) : ∃ i, T i = u ∨ T i = -u := by
  obtain ⟨k, p, zero, pivot⟩ := h
  choose c hc using fun i => Submodule.mem_span_singleton.1 (span_eq.le (Submodule.subset_span ⟨i, rfl⟩))
  have first (i l : Fin m) (hi : i < k) : ¬l < i := fun lt => by
    have u_ne : u (p l) ≠ 0 := fun e => by simpa [← hc l, e] using (pivot l (Nat.lt_trans lt hi)).2.1
    have c_eq : c i = 0 := by simpa [← hc i, u_ne] using (pivot i hi).1 _ ((pivot i hi).2.2 l lt).1
    simpa [← hc i, c_eq] using (pivot i hi).2.1
  obtain ⟨i, hi⟩ : ∃ i, T i ≠ 0 := by
    by_contra! none
    exact ne (Submodule.span_singleton_eq_bot.1 (span_eq ▸ Submodule.span_eq_bot.2 (Set.forall_mem_range.2 none)))
  have others (j) (hj : j ≠ i) : T j = 0 := zero j <| not_lt.1 fun lt =>
    hj.lt_or_gt.elim (first i j (not_le.1 (mt (zero i) hi))) (first j i lt)
  have line : Submodule.span ℤ (Set.range T) ≤ .span ℤ {T i} :=
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun j => by
    by_cases hj : j = i
    exacts [hj ▸ Submodule.mem_span_singleton_self _, others j hj ▸ zero_mem _]
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (line (span_eq.ge (Submodule.mem_span_singleton_self u)))
  have unit : a * c i = 1 := smul_left_injective ℤ ne (by simp only [mul_smul, hc, ha, one_smul])
  exact ⟨i, (Int.isUnit_iff.1 (.of_mul_eq_one_right a unit)).imp (by simp [← hc i, ·]) (by simp [← hc i, ·])⟩

/-- The complete list of Theorem 5.2 contains every vector of norm one, up to sign, as a row. -/
theorem IsComplete.exists_row_eq {m κ : ℕ} {G : Matrix (Fin m) (Fin m) ℤ} {u : Fin m → ℤ} (hG : Matrix.PosDef G)
    {y : MatrixInMemory κ (m * m) m} (list : IsHermiteList G y)
    (all : IsComplete G y) (unit : quad (ratM G) (ratV u) = 1) : ∃ i, y.mat i = u ∨ y.mat i = -u := by
  have norm_one : quad G u = 1 := by simpa [quad_map] using unit
  obtain ⟨summand, indecomposable⟩ := span_unit hG norm_one
  obtain ⟨ne, j, member_eq⟩ := (all _).2 ⟨summand, indecomposable⟩
  obtain ⟨i, row⟩ := (list.2.1 j).exists_row_eq (mt Submodule.span_singleton_eq_bot.2 ne) member_eq
  exact ⟨_, row⟩

private theorem outputWeight_le_of_sure {P : Prog Empty Empty} {ps input T} (halts : HaltsOn P ps input T) {m : ℕ}
    {ok good good' : BitVec m → Prop} (sure : outputWeight P ps T input ok = 1) (imp : ∀ y, ok y → good y → good' y) :
    outputWeight P ps T input good ≤ outputWeight P ps T input good' := by
  obtain ⟨ν, law⟩ := halts.exists_law m
  rw [← law] at sure
  have cover : {y | good y} ⊆ {y | good' y} ∪ {y | ok y}ᶜ := fun y hy => (em (ok y)).imp_left (imp y · hy)
  simpa only [PMF.pr_compl, sure, sub_self, add_zero, law] using (ν.pr_mono cover).trans (ν.pr_union_le ..)

/-- With probability at least `3/4` the vectors of norm one are rows of the output and their negatives. -/
theorem UnitsOnTables.vectors {P : Prog Empty Empty} {C e : ℕ} (h : UnitsOnTables P C e) {r κ : ℕ} (hr : 1 ≤ r)
    (hκ : 1 ≤ κ) (G X : MatrixInMemory κ r r) (R : RatWord κ 1 1) (hG : Matrix.PosDef G.mat) (hR : 2 ≤ R.mat 0 0)
    (hX : IsShortDual G.mat X.mat (R.mat 0 0)) :
    let input := toWords G ++ toWords X ++ R.words
    let N : ℝ := parN r (R.mat 0 0) * bits input ^ C
    Within P [r, κ] input N N fun p : (MatrixInMemory (bits input ^ e) (r * r) r → Prop) → ℝ =>
      3 / 4 ≤ p fun y => ∀ u, quad (ratM G.mat) (ratV u) = 1 → ∃ i, y.mat i = u ∨ y.mat i = -u := by
  obtain ⟨-, qubits, T, le, halts, sure, complete⟩ := h.choose_spec r κ hr hκ G X R hG hR hX
  refine ⟨qubits, T, le, halts, le_trans (by norm_num) (complete.trans ?_)⟩
  exact outputWeight_le_of_sure halts sure fun _ list all _ => all.exists_row_eq hG list

end IntLat

end QL
