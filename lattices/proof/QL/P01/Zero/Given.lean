/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Zero.Answers.Stored
public import QLStatement.P01.Text.Two.Given
public import QLStatement.P01.Classical
public import QL.P01.Zero.Runner
import QL.Quantum.Long.Closings.Words
import QL.P01.LongCircuits.Bridge
import QL.P01.Zero.Trusted.Self
import QL.Machine.Runs.Halting
import QL.P01.Sampler.Sizes
public import QL.Text.Alg.Loops.Counter
import QL.Run.Short.Lists

/-! # The oracle of (Sampler) that is made of two given programs (Section 9.3) -/

public section

namespace QL

open Crypto Alg
open scoped ENNReal

/-! ## The formats of the hypothesis (Sampler) of Section 9.3, for given programs -/

/-- The probabilities of the outputs do not change after every execution that occurs has ended. -/
private theorem EndsWithin.outputWeight_eq {A ps input T N m} (h : EndsWithin A ps input T) (le : T ≤ N)
    (good : BitVec m → Prop) : outputWeight A ps N input good = outputWeight A ps T input good := by
  have total : outputWeight A ps T input good + outputWeight A ps T input (¬good ·) = 1 := by
    rw [← (outputWeight_setWidth m.zero_le fun _ => True).symm.trans h]
    simp only [outputWeight, Prog.haltedPayoff, ← List.sum_map_add]
    exact congrArg _ (List.map_congr_left fun r _ => by by_cases good r.out <;> simp [*])
  have good_le := outputWeight_mono_time (P := A) (ps := ps) (input := input) le good
  have bad_le := outputWeight_mono_time (P := A) (ps := ps) (input := input) le (¬good ·)
  linarith [outputWeight_add_not_le (P := A) (ps := ps) (T := N) (input := input) good]

/-! ### Matrices in words -/

section
variable {κ r c : ℕ}

private theorem bits_toWords (y : MatrixInMemory κ r c) : QL.bits (toWords y) = 64 * (κ * (r * c)) :=
  congrArg (64 * ·) (Machine.length_toWords_mat y)

/-- Entries in the range of two's complement are read back. -/
private theorem MatrixInMemory.mat_of_range (pos : 1 ≤ κ) {A : Matrix (Fin r) (Fin c) ℤ}
    (h : ∀ i j, -2 ^ (64 * κ - 1) ≤ A i j ∧ A i j < 2 ^ (64 * κ - 1)) : (MatrixInMemory.of κ A).mat = A := by
  ext i j
  have row : (List.ofFn A).getD i 0 = A i := (show ∀ f : Fin r → Fin c → ℤ, (List.ofFn f).getD i 0 = f i by simp) A
  refine (MLWE.mat_word_apply _ i j).trans ?_
  rw [row, BitVec.toInt_ofInt_eq_self (by omega) (h i j).1 (h i j).2]

/-- A string is recovered from the matrix that it spells. -/
private theorem MatrixInMemory.of_mat (pos : 1 ≤ κ) (χ : MatrixInMemory κ r c) : MatrixInMemory.of κ χ.mat = χ :=
  Machine.mat_injective (mat_of_range pos fun _ _ => ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩)

private theorem MatrixInMemory.mat_of (pos : 1 ≤ κ) {A : Matrix (Fin r) (Fin c) ℤ}
    (h : ∀ i j, leafCount (A i j) ≤ 4 * κ) :
    (MatrixInMemory.of κ A).mat = A :=
  Long.mat_written pos fun i j => (abs_lt_two_pow_leafCount _).trans_le
    (pow_le_pow_right₀ one_le_two ((h i j).trans (by omega)))

private theorem RatWord.mat_of (pos : 1 ≤ κ) {A : Matrix (Fin r) (Fin c) ℚ} (h : ∀ i j, leafCount (A i j) ≤ 3 * κ) :
    (RatWord.of κ A).mat = A := by
  have num (i j) : leafCount (A i j).num ≤ 4 * κ := by
    have parts : leafCount (A i j).num + leafCount (A i j).den ≤ 3 * κ := h i j
    omega
  have den (i j) : leafCount ((A i j).den : ℤ) ≤ 4 * κ := by
    have parts : leafCount (A i j).num + leafCount (A i j).den ≤ 3 * κ := h i j
    have sign : leafCount ((A i j).den : ℤ) ≤ leafCount (A i j).den + 2 := leafCount_int_le _
    have two_le := size_natAbs_add_two_le (A i j).num
    omega
  ext i j
  simp [RatWord.mat, RatWord.of, MatrixInMemory.mat_of pos (A := A.map Rat.num) num,
    MatrixInMemory.mat_of pos (A := A.map fun a => a.den) den, Rat.num_div_den]

end

section
variable {Γ : Ctx}

section
variable {κ r c : Γ.ι → ℕ} (hκ : PolyU Γ κ) (hr : PolyU Γ r) (hc : PolyU Γ c)
include hκ hr hc

private derive_poly unary matrixBits
private theorem poly_intWords {A : ∀ i, Matrix (Fin (r i)) (Fin (c i)) ℤ} (hA : Poly Γ A) :
    Poly Γ fun i => toWords (MatrixInMemory.of (κ i) (A i)) :=
  have bits := Poly.rowsBits hκ (Poly.ofFn_fun (f := A) hA)
  .toWords (matrixBits.polyU hκ hr hc) (.bv_ofFnLE (matrixBits.polyU hκ hr hc) (by poly))

private theorem poly_ratWords {A : ∀ i, Matrix (Fin (r i)) (Fin (c i)) ℚ} (hA : Poly Γ A) :
    Poly Γ fun i => (RatWord.of (κ i) (A i)).words :=
  (poly_intWords hκ hr hc (by poly)).list_append (poly_intWords hκ hr hc (by poly))

theorem Poly.matWord_mat {y : ∀ i, MatrixInMemory (κ i) (r i) (c i)} (hy : Poly Γ y) : Poly Γ fun i => (y i).mat :=
  have words := Poly.toWords (matrixBits.polyU hκ hr hc) hy
  Long.Reads.ints hκ hr hc (.list_ofFn (by poly) (by poly))

end

namespace Sampler

variable (e₀ : ℕ × ℕ) (e C : ℕ)

/-- The outputs of `𝒜₀` on the Gram matrix `k`, for the budget `T`. -/
abbrev AuxWord (T : ℕ) (k : GramKey) : Type := MatrixInMemory (auxWords e₀ T k) k.1 k.1

/-- The outputs of `𝒜₁` on the instance `I`. -/
abbrev DrawWord (I : SamplingInstance) : Type := MatrixInMemory (bits (instWords I) ^ e) 1 I.D

/-- The factor `β ^ C` of the time of the programs, on instances of bit length `n`. -/
@[expose] def stepsOf (n : ℕ) : ℕ := (8 * n) ^ (3 * C)

/-- A bound for the time `T(D, β)` of the programs and for the length of the output of `𝒜₀`. -/
@[expose] noncomputable def needOf (I : SamplingInstance) : ℕ :=
  max ⌈IntLat.TT C I.D ((8 * leafCount I) ^ 3)⌉₊ (stepsOf e₀.2 (leafCount I) * units I.D ^ e₀.1)

/-- The same in integers. -/
@[expose] def needUnits (I : SamplingInstance) : ℕ :=
  max (stepsOf C (leafCount I) * units I.D) (stepsOf e₀.2 (leafCount I) * units I.D ^ e₀.1)

private theorem needOf_le (I : SamplingInstance) : needOf e₀ C I ≤ needUnits e₀ C I := by
  refine max_le_max_right _ (Nat.ceil_le.2 ?_)
  calc IntLat.TT C I.D ((8 * leafCount I) ^ 3) = ((8 * leafCount I) ^ 3 : ℕ) ^ C * IntLat.TT 0 I.D 1 := by
        simp [IntLat.TT, mul_comm]
    _ ≤ ((8 * leafCount I) ^ 3 : ℕ) ^ C * units I.D := by gcongr; exact IntLat.TT_le_units _
    _ = _ := by rw [stepsOf, pow_mul]; norm_cast

/-- The constant `c_s` of the oracle. -/
@[expose] def csOf : ℕ := 12 * e + 9

section
variable {k : Γ.ι → GramKey} {I : Γ.ι → SamplingInstance} {T : Γ.ι → ℕ}

theorem leafCount_key_le (I : SamplingInstance) : leafCount I.key ≤ leafCount I := by
  have dim : leafCount I.D ≤ 2 * I.D + 1 := leafCount_nat_le_of_lt Nat.lt_two_pow_self
  have form : I.D < leafCount I.S :=
    (Enumeration.card_fin _).ge.trans_lt (card_lt_leafCount (δ := fun _ => Fin I.D → ℚ) I.S)
  have center : I.D < leafCount I.c := (Enumeration.card_fin _).ge.trans_lt (card_lt_leafCount I.c)
  change leafCount I.D + leafCount I.b ≤ leafCount I.b + (leafCount I.S + (leafCount I.c + leafCount I.eighth))
  omega

derive_poly bd needUnits [leafCount, stepsOf] given fixed e₀ C, bd (leafCount I), bd (units I.D)

private theorem poly_run {m : Γ.ι → ℕ} {ps : Γ.ι → List ℕ} {input : Γ.ι → List Crypto.Word}
    (hps : Poly Γ fun i => (ps i).map UnaryNumber.mk) (hinput : Poly Γ input) (hT : PolyU Γ T) (hm : PolyU Γ m) :
    Poly Γ fun i => (⟨ps i, input i, T i, m i⟩ : RunQuery) := by poly

private theorem un_rank (hk : Poly Γ k) : PolyU Γ fun i => (k i).1 := by poly

private theorem poly_gramWord (hk : Poly Γ k) : Poly Γ fun i => toWords (gramWord (k i)) :=
  poly_intWords hk.un_leafCount (un_rank hk) (un_rank hk) hk.sigma_snd

/-- The number of words of a matrix is computed from its shape. -/
private theorem un_matWords {κ r c : Γ.ι → ℕ} {x : ∀ i, MatrixInMemory (κ i) (r i) (c i)} (hκ : PolyU Γ κ)
    (hr : PolyU Γ r) (hc : PolyU Γ c) : PolyU Γ fun i => (toWords (x i)).length :=
  (matrixBits.polyU hκ hr hc).un_words.congr fun _ => by simp [toWords]

theorem un_auxWords (hk : Poly Γ k) (hT : PolyU Γ T) : PolyU Γ fun i => auxWords e₀ (T i) (k i) :=
  have exponent := (Poly.un_const e₀.1).un_mul ((un_rank hk).toPoly.un_size.un_pow 2)
  have size := (Poly.un_const 64).un_mul
    (un_matWords (x := fun i => gramWord (k i)) hk.un_leafCount (un_rank hk) (un_rank hk))
  have stored := ((Poly.const 2).nat_pow exponent).nat_mul (size.un_pow e₀.2).toPoly
  .of_bd (stored.nat_min hT.toPoly) (by poly [auxWords])

private theorem un_dim (hI : Poly Γ I) : PolyU Γ fun i => (I i).D := by poly

private theorem poly_instWords (hI : Poly Γ I) : Poly Γ fun i => instWords (I i) := by
  have hκ := hI.un_leafCount
  have hD := un_dim hI
  have eps : Poly Γ fun i => (I i).eps := .ite' hI.instance_eighth.eq_true (.const _) (.const _)
  exact (((poly_gramWord hI.instance_key).list_append (by poly [poly_ratWords])).list_append
    (poly_ratWords hκ hD hD hI.instance_S)).list_append (by poly [poly_ratWords, Poly.instance_c])

private theorem un_drawWords (hI : Poly Γ I) : PolyU Γ fun i => bits (instWords (I i)) ^ e := by
  have hD := un_dim hI
  have words {r c} (hr : PolyU Γ r) (hc : PolyU Γ c) := (matrixBits.polyU hI.un_leafCount hr hc).un_words
  have one : PolyU Γ fun _ => 1 := .un_const 1
  have form := (matrixBits.polyU hI.instance_key.un_leafCount hD hD).un_words
  have count : PolyU Γ fun i => (instWords (I i)).length :=
    (((form.un_add ((words one one).un_add (words one one))).un_add ((words hD hD).un_add (words hD hD))).un_add
      ((words one hD).un_add (words one hD))).congr fun _ => by
        simp [instWords, RatWord.words, toWords, leafCount, add_assoc]
  exact ((Poly.un_const 64).un_mul count).un_pow e

theorem poly_prepRun (hk : Poly Γ k) (hT : PolyU Γ T) : Poly Γ fun i => prepRun e₀ (T i) (k i) :=
  have hD := un_rank hk
  poly_run (hD.cons (hk.un_leafCount.cons .nil)) (poly_gramWord hk) hT (matrixBits.polyU (un_auxWords e₀ hk hT) hD hD)

theorem poly_drawRun {X : ∀ i, GramAux (I i).key} (hI : Poly Γ I) (hX : Poly Γ X) (hT : PolyU Γ T) :
    Poly Γ fun i => drawRun e₀ e (T i) (I i) (X i) :=
  have hD := un_dim hI
  poly_run (hD.cons (hI.instance_key.un_leafCount.cons (hI.un_leafCount.cons .nil)))
    ((poly_instWords hI).list_append (poly_intWords (un_auxWords e₀ hI.instance_key hT) hD hD hX)) hT
    (matrixBits.polyU (un_drawWords e hI) (.un_const 1) hD)

theorem poly_auxMat {χ : ∀ i, AuxWord e₀ (T i) (k i)} (hk : Poly Γ k) (hT : PolyU Γ T) (hχ : Poly Γ χ) :
    Poly Γ fun i => (χ i).mat := by poly [un_auxWords, Poly.matWord_mat]

theorem poly_drawRow {y : ∀ i, DrawWord e (I i)} (hI : Poly Γ I) (hy : Poly Γ y) : Poly Γ fun i => (y i).mat 0 := by
  poly [un_drawWords, un_dim, Poly.matWord_mat]

theorem small_auxMat (hk : PBd Γ fun i => leafCount (k i)) (hT : PBd Γ T) :
    Small Γ (fun i => GramAux (k i)) fun i X => ∃ χ : AuxWord e₀ (T i) (k i), X = χ.mat :=
  have hD : PBd Γ fun i => (k i).1 := hk.of_le fun i => ((Enumeration.card_fin _).ge.trans
    (card_lt_leafCount (δ := fun _ => Fin (k i).1 → ℤ) (k i).2).le).trans (Nat.le_add_left ..)
  have bits := (PBd.const 64).mul (hT.of_le fun i => min_le_right _ (T i))
  (Small.finPi hD (.finPi hD (.int_abs_le_two_pow bits))).mono fun _ _ ⟨χ, e⟩ => e ▸ Long.abs_mat_le χ

end

/-! ### Sizes -/

section
variable (I : SamplingInstance)

private theorem four_le_leafCount : 4 ≤ leafCount I :=
  (Nat.add_le_add_right (enc I.b).size_pos 3).trans leafCount_b_add_le

private theorem leafCount_parts_le :
    leafCount I.b ≤ leafCount I ∧ leafCount I.S ≤ leafCount I ∧ leafCount I.c ≤ leafCount I := by
  have parts : leafCount I = leafCount I.b + (leafCount I.S + (leafCount I.c + leafCount I.eighth)) := rfl
  omega

private theorem dim_le_leafCount : I.D ≤ leafCount I :=
  ((Enumeration.card_fin _).ge.trans (card_lt_leafCount I.c).le).trans (leafCount_parts_le I).2.2

private theorem bits_instWords_le : bits (instWords I) ≤ (8 * leafCount I) ^ 3 := by
  have words :
      (instWords I).length = leafCount I.key * (I.D * I.D) + leafCount I * (2 * (I.D * I.D) + 2 * I.D + 2) := by
    simp only [instWords, List.length_append, Machine.length_toWords_mat, Machine.length_words_rat]
    ring
  have key := leafCount_key_le I
  have dim := dim_le_leafCount I
  have four := four_le_leafCount I
  calc 64 * (instWords I).length
      ≤ 64 * (leafCount I * (leafCount I * leafCount I) +
        leafCount I * (2 * (leafCount I * leafCount I) + 2 * leafCount I + 2)) := by
        rw [words]; gcongr
    _ = 64 * (leafCount I * (3 * (leafCount I * leafCount I) + 2 * leafCount I + 2)) := by ring
    _ ≤ 64 * (leafCount I * (8 * (leafCount I * leafCount I))) := by gcongr; nlinarith
    _ = _ := by ring

private theorem bits_gram_le : bits (toWords (gramWord I.key)) ≤ (8 * leafCount I) ^ 3 := by
  have dim := dim_le_leafCount I
  have key := leafCount_key_le I
  calc _ = 64 * (leafCount I.key * (I.D * I.D)) := bits_toWords _
    _ ≤ 512 * (leafCount I * (leafCount I * leafCount I)) := by gcongr; norm_num
    _ = _ := by ring

theorem sampAns_drawWord (y : DrawWord e I) : sampAns (csOf e) I (y.mat 0) := by
  have four := four_le_leafCount I
  have words : bits (instWords I) ^ e ≤ leafCount I ^ (12 * e) :=
    calc _ ≤ ((8 * leafCount I) ^ 3) ^ e := Nat.pow_le_pow_left (bits_instWords_le I) e
      _ ≤ ((leafCount I ^ 3 * leafCount I) ^ 3) ^ e := by
        gcongr
        exact le_trans (by norm_num) (Nat.pow_le_pow_left four 3)
      _ = _ := by ring
  have entry (j) : leafCount (y.mat 0 j) ≤ 2 * (64 * leafCount I ^ (12 * e)) + 5 :=
    (leafCount_int_le_of_le (Long.abs_mat_le y 0 j)).trans (by gcongr)
  have indices := (leafCount_enum_le I.c).trans (leafCount_parts_le I).2.2
  have dim := dim_le_leafCount I
  have pos : 1 ≤ leafCount I ^ (12 * e) := Nat.one_le_pow _ _ (by omega)
  calc leafCount (y.mat 0) ≤ leafCount I + leafCount I * (2 * (64 * leafCount I ^ (12 * e)) + 5) :=
        (leafCount_fun_le (y.mat 0) entry).trans (by rw [Enumeration.card_fin]; gcongr)
    _ ≤ leafCount I * (4 ^ 8 * leafCount I ^ (12 * e)) := by
      rw [← mul_one_add]
      gcongr
      omega
    _ ≤ leafCount I * (leafCount I ^ 8 * leafCount I ^ (12 * e)) := by gcongr
    _ = _ := by rw [csOf]; ring

theorem sampAns_zero : sampAns (csOf e) I 0 :=
  have zero : (0 : DrawWord e I).mat 0 = 0 := congrFun Machine.mat_zero 0
  zero ▸ sampAns_drawWord e I 0

private theorem mat_eps : (RatWord.of (leafCount I) (.of fun (_ _ : Fin 1) => I.eps)).mat 0 0 = I.eps := by
  have short : leafCount I.eps ≤ 3 * 4 := by
    unfold SamplingInstance.eps
    split <;> decide +kernel
  have fits := short.trans (Nat.mul_le_mul_left 3 (four_le_leafCount I))
  exact congrFun₂ (RatWord.mat_of (enc I).size_pos fun _ _ => fits) 0 0

private theorem mat_gramWord : (gramWord I.key).mat = I.b :=
  MatrixInMemory.mat_of (enc I.key).size_pos fun i j =>
    (leafCount_entry_le I.b i j).trans ((Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left (leafCount I.key) four_pos))

/-- The output of `𝒜₀` is read whole. -/
private theorem storedWords_le :
    IntLat.storedWords e₀ I.D (bits (toWords (gramWord I.key))) ≤ needOf e₀ C I := by
  have exponent : I.D.size ^ 2 ≤ unitsExp I.D := by unfold unitsExp; omega
  refine le_trans ?_ (le_max_right ..)
  rw [IntLat.storedWords, stepsOf, units, mul_comm, pow_mul (8 * leafCount I), ← pow_mul 2, mul_comm (unitsExp _)]
  gcongr
  exact bits_gram_le I

theorem auxWords_eq {T : ℕ} (hT : needOf e₀ C I ≤ T) :
    auxWords e₀ T I.key = IntLat.storedWords e₀ I.D (bits (toWords (gramWord I.key))) :=
  min_eq_left ((storedWords_le e₀ C I).trans hT)

theorem auxWords_lt {T : ℕ} (hT : needOf e₀ C I < T) : auxWords e₀ T I.key < T :=
  (min_le_left ..).trans_lt ((storedWords_le e₀ C I).trans_lt hT)

private theorem one_le_storedWords (hD : I.D ≠ 0) :
    1 ≤ IntLat.storedWords e₀ I.D (bits (toWords (gramWord I.key))) := by
  have pos : 0 < (enc I.key).size := (enc I.key).size_pos
  rw [bits_toWords, IntLat.storedWords]
  exact Nat.succ_le_of_lt (by positivity)

/-- The time of (Sampler), on the inputs that are written for the instance `I`. -/
private theorem TT_le_steps {β N : ℕ} (hβ : β ≤ (8 * leafCount I) ^ 3) (hN : needOf e₀ C I ≤ N) :
    IntLat.TT C I.D β ≤ N :=
  (IntLat.TT_mono C le_rfl hβ).trans (Nat.ceil_le.1 (le_of_max_le_left hN))

end

/-! ### The hypothesis -/

variable (A₀ A₁ : Prog Empty Empty)

/-- What (Sampler) says of the executions `prepRun` and `drawRun`, for the relation `Aux` between a Gram matrix and
the outputs of `𝒜₀`. -/
structure Formats (Aux : ∀ k : GramKey, GramAux k → Prop) : Prop where
  prep : ∀ I : SamplingInstance, I.Valid → I.D ≠ 0 → ∀ {T N : ℕ}, needOf e₀ C I ≤ N → N ≤ T →
    LasVegasIn A₀ (prepRun e₀ T I.key).ps (prepRun e₀ T I.key).input N fun χ : AuxWord e₀ T I.key => Aux I.key χ.mat
  ends : ∀ I : SamplingInstance, I.Valid → I.D ≠ 0 → ∀ X, Aux I.key X → ∀ T, needOf e₀ C I ≤ T →
    EndsWithin A₁ (drawRun e₀ e T I X).ps (drawRun e₀ e T I X).input T
  close : ∀ I : SamplingInstance, I.Valid → I.D ≠ 0 → ∀ X, Aux I.key X → ∀ T, needOf e₀ C I ≤ T →
    ∀ A : Set (Fin I.D → ℤ), |outputWeight A₁ (drawRun e₀ e T I X).ps T (drawRun e₀ e T I X).input
      (fun y : DrawWord e I => y.mat 0 ∈ A) - I.law.prob A| ≤ I.eps

variable {e₀ e C A₀ A₁}

theorem exists_formats (h : IntLat.HypSampler A₀ A₁ C e₀ e) : ∃ Aux, Formats e₀ e C A₀ A₁ Aux := by
  obtain ⟨Aux, prep, draw⟩ := h
  have within (I : SamplingInstance) (valid : I.Valid) (hD : I.D ≠ 0)
      (X) (aux : Aux (gramWord I.key) (MatrixInMemory.of _ X))
      (T) (hT : needOf e₀ C I ≤ T) :
      ∃ T₀ ≤ T, EndsWithin A₁ (drawRun e₀ e T I X).ps (drawRun e₀ e T I X).input T₀ ∧ ∀ A,
        |outputWeight A₁ (drawRun e₀ e T I X).ps T₀ (drawRun e₀ e T I X).input
          (fun y : DrawWord e I => y.mat 0 ∈ A) - I.law.prob A| ≤ I.eps := by
    have pos : 1 ≤ leafCount I := (enc I).size_pos
    have ⟨_, form, center⟩ := leafCount_parts_le I
    have time := TT_le_steps e₀ C I (bits_instWords_le I) hT
    obtain ⟨ends, -, close⟩ := draw I valid hD.bot_lt _ (leafCount I) (enc I.key).size_pos pos (gramWord I.key)
      (.of _ (.of fun _ _ => I.eps)) (.of _ I.S) (.of _ (.of fun _ => I.c)) _ (mat_gramWord I)
      (RatWord.mat_of pos fun i j => (leafCount_entry_le I.S i j).trans (by omega))
      (congrFun (RatWord.mat_of pos fun _ j => (leafCount_apply_le I.c j).trans (by omega)) 0) (mat_eps I) aux
    dsimp only [drawRun]
    rw [auxWords_eq e₀ C I hT]
    exact ⟨_, Nat.floor_le_of_le time, ends, close⟩
  refine ⟨fun k X => Aux (gramWord k) (MatrixInMemory.of _ X), fun I valid hD T N hN hT => ?_,
    fun I valid hD X aux T hT => ?_, fun I valid hD X aux T hT A => ?_⟩
  · have time := TT_le_steps e₀ C I (bits_gram_le I) hN
    have run := prep I.D _ (Nat.pos_of_ne_zero hD) (enc I.key).size_pos (gramWord I.key)
      ((mat_gramWord I).symm ▸ isForm_of_valid valid)
    dsimp only [prepRun, AuxWord]
    rw [auxWords_eq e₀ C I (hN.trans hT)]
    exact run.1.mono time fun χ aux => (MatrixInMemory.of_mat (one_le_storedWords e₀ I hD) χ).symm ▸ aux
  · obtain ⟨T₀, le, ends, -⟩ := within I valid hD X aux T hT
    exact (ends.outputWeight_eq le _).trans ends
  · obtain ⟨T₀, le, ends, close⟩ := within I valid hD X aux T hT
    exact ends.outputWeight_eq le _ ▸ close A

end Sampler

end

/-! ## The oracle -/

private theorem IntLat.one_le_TT (D : ℕ) : 1 ≤ IntLat.TT 0 D 1 := by
  obtain rfl | hD := D.eq_zero_or_pos
  · simp [IntLat.TT]
  have hD' : (1 : ℝ) ≤ D := mod_cast hD
  have lg : 0 ≤ Real.logb 2 D := Real.logb_nonneg one_lt_two hD'
  have lg_four : 1 ≤ Real.logb 2 (4 * D) :=
    (Real.le_logb_iff_rpow_le one_lt_two (by linarith)).2 (by norm_num; linarith)
  have lg_lg : 0 ≤ Real.logb 2 (Real.logb 2 (4 * D)) := Real.logb_nonneg one_lt_two lg_four
  simpa [IntLat.TT] using Real.one_le_rpow hD' (by positivity)

/-- Only «failure» is charged. -/
private theorem Alg.OutLaw.wp_le_none {α : Type} {t : Alg runSig (Option α)} {μ} (h : t.OutLaw μ) {f x}
    (fail : f none ≤ x) (success : ∀ a, f (some a) = 0) : t.wp (runLaws.fn 0) 0 f ≤ μ none * x := by
  rw [h.wp, tsum_eq_single none (by rintro (_ | a) ne <;> simp_all)]
  exact mul_le_mul_right fail _

private theorem mean_le {α} {t : Alg runSig α} : t.events runLaws ≤ t.events runAll :=
  wp_mono_laws runLaws_subset le_rfl le_rfl

private theorem Runner.events_le {A t} (h : Runner A t) (q : RunQuery) : (t q).events runAll ≤ 1 :=
  have ⟨_, _, _, _, run, _⟩ := h.runs q
  run ▸ (Laws.fn_le_const (L := runAll) (p := 1) (x := 0) fun _ _ => le_rfl).trans_eq (add_zero _)

namespace Sampler

variable (e₀ : ℕ × ℕ) (e : ℕ) (t₀ t₁ : ∀ q, Alg runSig (clockSig.Answer q)) (u : ∀ n, Alg runSig (coinSig.Answer n))

/-- The given programs, executed by `t₀` and `t₁`, and the random bits `u`. -/
@[expose] def givenPair : Pair where
  prep B k := ((given e₀ e B).prep k).subst (either (either t₀ t₁) u)
  draw B I X := ((given e₀ e B).draw I X).subst (either (either t₀ t₁) u)
  coin := u
  cs := csOf e

/-- If `read` finds nothing in the output of `t`, the budget `B` is used up and `a` is returned. -/
private def orSpend {α β : Type} (B : ℕ) (t : Alg runSig α) (read : α → Option β) (a : β) : Alg runSig β :=
  t.bind fun o => (read o).elim (((spend B).subst u).bind fun _ => .pure a) .pure

/-- `𝒜₀` is executed for `B` steps. -/
private def attempt (B : ℕ) (k : GramKey) : Alg runSig (Option (GramAux k)) :=
  orSpend u B (t₀ (prepRun e₀ B k)) (fun o : Option (AuxWord e₀ B k × ℕ) =>
    o.elim none fun χ => if auxWords e₀ B k < B then some (some χ.1.mat) else none) none

/-- `𝒜₁` is executed for `B` steps. -/
private def sampled (B : ℕ) (I : SamplingInstance) (X : GramAux I.key) : Alg runSig (Fin I.D → ℤ) :=
  orSpend u B (t₁ (drawRun e₀ e B I X)) (fun o : Option (DrawWord e I × ℕ) => o.elim none fun y => some (y.1.mat 0)) 0

variable {e₀ e t₀ t₁ u} {B : ℕ} {k : GramKey} {I : SamplingInstance}

private theorem prep_eq :
    (givenPair e₀ e t₀ t₁ u).prep B k = if k.1 = 0 then .pure 0 else retry (attempt e₀ t₀ u B k) := by
  refine (apply_ite (Alg.subst _) ..).trans (congrArg _ (congrArg retry (congrArg (Alg.bind _) (funext ?_))))
  rintro (_ | _)
  · exact congrArg (Alg.bind · _) (subst_subst ..)
  by_cases short : auxWords e₀ B k < B <;> simp only [short, ↓reduceIte, decide_true, decide_false]
  exacts [rfl, congrArg (Alg.bind · _) (subst_subst ..)]

private theorem draw_eq {X} :
    (givenPair e₀ e t₀ t₁ u).draw B I X = if I.D = 0 then .pure 0 else sampled e₀ e t₁ u B I X := by
  refine (apply_ite (Alg.subst _) ..).trans (congrArg _ (congrArg (Alg.bind _) (funext ?_)))
  rintro (_ | _)
  exacts [congrArg (Alg.bind · _) (subst_subst ..), rfl]

private theorem out_attempt {X} (h : (attempt e₀ t₀ u B k).Out runLaws.ans (some X)) :
    ∃ χ : AuxWord e₀ B k × ℕ, (t₀ (prepRun e₀ B k)).Out runLaws.ans (some χ) ∧ X = χ.1.mat := by
  obtain ⟨_ | χ, run, rest⟩ := h
  · obtain ⟨_, -, ⟨⟩⟩ := rest
  · by_cases short : auxWords e₀ B k < B <;> simp only [short, ↓reduceIte] at rest
    · exact ⟨χ, run, Option.some.inj rest⟩
    · obtain ⟨_, -, ⟨⟩⟩ := rest

private theorem prepared {X} (h : (givenPair e₀ e t₀ t₁ u).Prepared B k X) (hk : k.1 ≠ 0) :
    ∃ χ : AuxWord e₀ B k × ℕ, (t₀ (prepRun e₀ B k)).Out runLaws.ans (some χ) ∧ X = χ.1.mat := by
  rw [Pair.Prepared, prep_eq, ite_eq_right hk] at h
  exact out_attempt (out_retry.1 h)

private theorem exists_auxWord {X} (h : (givenPair e₀ e t₀ t₁ u).Prepared B k X) :
    ∃ χ : AuxWord e₀ B k, X = χ.mat := by
  by_cases hk : k.1 = 0
  · have : IsEmpty (Fin k.1) := by rw [hk]; infer_instance
    exact ⟨0, Subsingleton.elim ..⟩
  · obtain ⟨χ, -, same⟩ := prepared h hk
    exact ⟨χ.1, same⟩

private theorem events_spend (hu : Coins u) : ((spend B).subst u).events runAll ≤ 4 * (B + 1 : ℕ) := by
  have one : (u 0).events runAll ≤ 1 := by
    obtain ⟨_, _, run, -⟩ := hu.follows 0
    exact run ▸ (Laws.fn_le_const (L := runAll) (p := 1) (x := 0) fun _ _ => le_rfl).trans_eq (add_zero _)
  have calls : (spend B).events (.on ⊤) ≤ B * (1 + 1) + 1 := wp_collect_le fun _ _ => wp_ask_le ..
  have asked : (spend B).Asks ⊤ (· = 0) := .collect fun _ _ => .ask rfl
  refine (events_subst_le (ans := ⊤) (fun _ _ _ _ => trivial) fun n o => asked n o ▸ one).trans
    ((mul_le_mul_right calls _).trans ?_)
  exact_mod_cast (by omega)

variable {A₀ A₁ : Prog Empty Empty}

private theorem attempt_calls (h₀ : Runner A₀ t₀) : ¬(attempt e₀ t₀ u B k).Out (uncounted runLaws.ans ⊤) none := by
  obtain ⟨_, _, _, _, run, -⟩ := h₀.runs (prepRun e₀ B k)
  rintro ⟨_, out, -⟩
  obtain ⟨_, silent, -⟩ := run ▸ out
  exact silent.2 trivial

section Uniform

variable (h₀ : Runner A₀ t₀) (h₁ : Runner A₁ t₁) (hu : Coins u) {Γ : Ctx} {B : Γ.ι → ℕ}
  (hB : PolyU Γ B)
include hB

include hu in
private theorem timed_spend : Timed Γ runAll (fun i => (spend (B i)).subst u) 1 1 :=
  hu.served.subst (ans₀ := ⊤) (fun _ _ _ _ => trivial)
    (fun _ => .collect_unary hB (.ask (PolyT.const _) (.of_le (.const 1) fun _ _ _ => le_rfl)))
    ((hB.bd.mul (.const 2)).add (.const 1))
    (fun i => (wp_collect_le fun _ _ => wp_ask_le ..).trans_eq (by push_cast; norm_num)) (.const 1)
    fun _ => .collect fun _ _ => .ask ⟨trivial, by simp, by simp⟩

include hu in
private theorem timed_orSpend {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {t : ∀ i, Alg runSig (α i)}
    {read : ∀ i, α i → Option (β i)} {a : ∀ i, β i} (run : Timed Γ runAll t 1 1) (one : ∀ i, (t i).events runAll ≤ 1)
    (reads : Poly (Γ.ext α fun i => (t i).Out runLaws.ans) fun p => read p.1 p.2.1) (ha : Poly Γ a) :
    Timed Γ runAll (fun i => orSpend u (B i) (t i) (read i) (a i)) 1 1 := by
  have wait := timed_spend hu hB
  obtain ⟨_, hd, _, hq, runFits⟩ := run.fits
  obtain ⟨_, hd', _, hq', waitFits⟩ := wait.fits
  refine ⟨run.feas.bind (by poly),
    ⟨_, ((PBd.const 4).mul (hB.bd.add (.const 1))).add (.const 1), fun i => ?_⟩, _, hd.max hd', _, hq.max hq', fun i =>
      ((runFits i).mono fun _ under => under.mono (le_max_left ..) (le_max_left ..)).bind fun o _ => ?_⟩
  · refine (wp_bind_le (good_runAll 1) (one i) (r' := 4 * (B i + 1 : ℕ)) fun o _ => ?_).trans_eq (by push_cast; ring)
    cases read i o
    exacts [events_spend hu, zero_le]
  · cases read i o
    exacts [((waitFits i).mono fun _ under => under.mono (le_max_right ..) (le_max_right ..)).bind fun _ _ => .pure,
      .pure]

include h₀ hu in
private theorem timed_attempt {k : Γ.ι → GramKey} (hk : Poly Γ k) :
    Timed Γ runAll (fun i => attempt e₀ t₀ u (B i) (k i)) 1 1 :=
  timed_orSpend hu hB
    (h₀.served.call (q := fun i => prepRun e₀ (B i) (k i)) (poly_prepRun e₀ hk hB) fun _ => trivial)
    (fun _ => h₀.events_le _) (.option_elim .var .none (.ite' ((un_auxWords e₀ hk hB).toPoly.nat_lt hB.toPoly).weaken⁺
      (.some (.some (poly_auxMat e₀ hk.weaken⁺ hB.weaken⁺ Poly.var.fst))) .none)) .none

include h₁ hu in
private theorem timed_sampled {I : Γ.ι → SamplingInstance} {X : ∀ i, GramAux (I i).key} (hI : Poly Γ I)
    (hX : Poly Γ X) : Timed Γ runAll (fun i => sampled e₀ e t₁ u (B i) (I i) (X i)) 1 1 :=
  have hm := un_dim hI
  timed_orSpend hu hB
    (h₁.served.call (q := fun i => drawRun e₀ e (B i) (I i) (X i)) (poly_drawRun e₀ e hI hX hB) fun _ => trivial)
    (fun _ => h₁.events_le _) (.option_elim .var .none (.some (poly_drawRow e hI.weaken.weaken Poly.var.fst))) (by poly)

end Uniform

private theorem poly_key : Poly (budgeted fun I => enc I.key) fun p => p.1.1.key :=
  Poly.weaken (Γ := instances fun I => enc I.key) ⟨.inp, PBd.sz.of_le fun I => leafCount_key_le I.1⟩

private theorem timed_round (h₀ : Runner A₀ t₀) (hu : Coins u) : Timed (budgeted fun I => enc I.key) runAll
    (fun p => attempt e₀ t₀ u p.2.1.n p.1.1.key) (fun p => IntLat.TT 0 p.1.1.D 1) fun p => IntLat.TT 0 p.1.1.D 1 :=
  (timed_attempt h₀ hu .var poly_key).mono (fun _ => IntLat.one_le_TT _) fun _ => IntLat.one_le_TT _

section Mean

variable {C : ℕ} {Aux} (formats : Formats e₀ e C A₀ A₁ Aux) (h₀ : Runner A₀ t₀) (h₁ : Runner A₁ t₁) (hu : Coins u)
  (valid : I.Valid) {N : ℕ} (hN : needOf e₀ C I ≤ N)
include formats h₀ valid hN

include hu in
/-- By Markov's inequality `𝒜₀` is cut off with probability at most `N / (B + 1)`, at the price of `4 (B + 1)`. -/
private theorem events_prep (hD : I.D ≠ 0) (hB : 2 * N < B) :
    (retry (attempt e₀ t₀ u B I.key)).events runLaws ≤ (8 * N + 4 : ℕ) := by
  obtain ⟨μ, law, isLaw⟩ := h₀.law (prepRun e₀ B I.key)
  have short : auxWords e₀ B I.key < B := auxWords_lt e₀ C I (by omega)
  have cut : μ none * (B + 1 : ℕ) ≤ N := by
    refine (mul_le_mul_left (isLaw.none_le (formats.prep I valid hD hN (by omega))) _).trans_eq ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
    congr
    push_cast
    exact div_mul_cancel₀ _ (by positivity)
  have round : (attempt e₀ t₀ u B I.key).events runLaws ≤ 1 + 4 * N := by
    refine (wp_le_cost_add (t := t₀ (prepRun e₀ B I.key))).trans (add_le_add (mean_le.trans (h₀.events_le _))
      ((law.wp_le_none (mean_le.trans (events_spend hu)) fun _ => by simp only [short]; rfl).trans ?_))
    rw [mul_left_comm]
    exact mul_le_mul_right cut _
  have half : (attempt e₀ t₀ u B I.key).prob runLaws (· = none) ≤ 2⁻¹ := by
    refine (law.wp_le_none (x := 1) prob_le_one fun _ => by simp only [short]; exact ite_eq_right nofun).trans ?_
    rw [mul_one, ENNReal.le_inv_iff_mul_le, ← ENNReal.mul_le_mul_iff_left (c := (B + 1 : ℕ)) (by simp) (by simp),
      mul_right_comm, one_mul]
    exact (mul_le_mul_left cut _).trans (mod_cast (by omega))
  exact (((Spends.of_cost (ans := ⊤) round).imp (by rintro (_ | _) - <;> trivial)).retry (P := ⊤) half).cost.trans_eq
    (by simp; ring)

include h₁ in
/-- `𝒜₁` ends in time: the call is one event, and the answer is Gaussian. -/
private theorem suffices_sampled (hD : I.D ≠ 0) (hB : N ≤ B) {X} (hX : (givenPair e₀ e t₀ t₁ u).Prepared B I.key X) :
    (sampled e₀ e t₁ u B I X).events runLaws ≤ 1 ∧ ∀ f,
      (sampled e₀ e t₁ u B I X).wp (runLaws.fn 0) 0 f ≤ (gaussOn (sampAns (csOf e))).fn 0 I f := by
  obtain ⟨χ, run, rfl⟩ := prepared hX hD
  obtain ⟨μ₀, law₀, isLaw₀⟩ := h₀.law (prepRun e₀ B I.key)
  have aux : Aux I.key χ.1.mat := isLaw₀.good_of_ne_zero (formats.prep I valid hD hN hB) (law₀.sure _ run)
  obtain ⟨μ, law, isLaw⟩ := h₁.law (drawRun e₀ e B I χ.1.mat)
  have ends := formats.ends I valid hD _ aux B (hN.trans hB)
  have never := isLaw.none_eq_zero ends
  refine ⟨?_, fun f => ?_⟩
  · refine (wp_le_cost_add (t := t₁ (drawRun e₀ e B I χ.1.mat))).trans ((add_le_add (mean_le.trans (h₁.events_le _))
      ((law.wp_le_none le_rfl fun _ => ?_).trans_eq ?_)).trans_eq (add_zero _))
    exacts [rfl, by rw [never, zero_mul]]
  have direct : (sampled e₀ e t₁ u B I χ.1.mat).wp (runLaws.fn 0) 0 f = ((t₁ (drawRun e₀ e B I χ.1.mat)).bind
      fun o : Option (DrawWord e I × ℕ) => .pure (o.elim 0 (·.1.mat 0))).wp (runLaws.fn 0) 0 f := by
    refine (law.wp _).trans ((tsum_congr ?_).trans (law.wp _).symm)
    rintro (_ | y)
    exacts [by rw [never, zero_mul, zero_mul], rfl]
  refine (direct.trans ((law.map _).wp f)).trans_le
    (le_add_self.trans (Laws.le_fn (L := gaussOn _) (p := 0) ⟨fun _ => ?_, ?_⟩))
  · exact isLaw.tv_le never (fun y : DrawWord e I => y.mat 0) (fun _ => rfl)
      (formats.close I valid hD _ aux B (hN.trans hB))
  · intro y occurs
    obtain ⟨_ | w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 occurs
    exacts [sampAns_zero e I, sampAns_drawWord e I w.1]

include h₁ hu in
private theorem suffices_given (hB : 8 * N + 4 ≤ B) : (givenPair e₀ e t₀ t₁ u).Suffices B (8 * N + 4) I where
  prep := by
    rw [prep_eq]
    split
    exacts [zero_le, events_prep formats h₀ hu valid hN ‹_› (by omega)]
  draw X hX := by
    rw [draw_eq]
    split
    exacts [zero_le, (suffices_sampled formats h₀ h₁ valid hN ‹_› (by omega) hX).1.trans (mod_cast (by omega))]
  gaussian X hX f := by
    rw [draw_eq]
    split
    exacts [le_gaussOn_zero ‹_› (sampAns_zero e I) f,
      (suffices_sampled formats h₀ h₁ valid hN ‹_› (by omega) hX).2 f]

end Mean

/-- Programs that satisfy (Sampler) can be used in the proof of Corollary 9.9. -/
theorem Formats.good {C Aux} (formats : Formats e₀ e C A₀ A₁ Aux) (h₀ : Runner A₀ t₀) (h₁ : Runner A₁ t₁)
    (hu : Coins u) : (givenPair e₀ e t₀ t₁ u).Good where
  sure B I _ X _ := by
    rw [draw_eq]
    split
    · exact .pure (sampAns_zero e I)
    · rintro _ ⟨_ | y, -, out⟩
      · obtain ⟨_, -, rfl⟩ := out
        exact sampAns_zero e I
      · exact out ▸ sampAns_drawWord e I y.1
  mean := ⟨fun I => 8 * needUnits e₀ C I.1 + 4,
    ((PBd.const 8).mul (needUnits.bd (Γ := gauged) (I := (·.1)) (e₀ := e₀) (C := C) .one_of_two .two_of_two)).add
    (.const 4), fun I _ => suffices_given formats h₀ h₁ hu I.2 (needOf_le e₀ C I.1)⟩
  small :=
    have budget : PolyU (budgeted fun I => enc I.key) fun p => p.2.1.n := .var
    (small_auxMat e₀ poly_key.leafCount budget.bd).mono fun _ _ => exists_auxWord
  feas_prep := by
    have gram : Poly (budgeted fun I => enc I.key) fun p => p.1.1.b := PolyT.tl poly_key
    have dim : PolyU (budgeted fun I => enc I.key) fun p => p.1.1.D := gram.enum_of_matrix.card.congr fun _ => by simp
    exact (Feas.ite (dim.toPoly.eq (.const 0))
      (.pure (Poly.matrix_zero (.fin dim) (.fin dim) (.const (0 : ℤ))).weakenSub)
      (timed_round h₀ hu).feas.retry.weakenSub).congr fun p => (prep_eq (k := p.1.1.key)).symm
  fits_prep := by
    obtain ⟨d, hd, q, hq, fits⟩ := (timed_round (e₀ := e₀) h₀ hu).fits
    refine ⟨d, hd, q, hq, fun p => ?_⟩
    rw [prep_eq]
    split
    exacts [.pure, (fits p).retry]
  spaced := by
    obtain ⟨R, hR, events⟩ := (timed_round (e₀ := e₀) h₀ hu).events
    refine ⟨fun p => 2 * R p + 1, ((PBd.const 2).mul hR).add (.const 1), fun p => ?_⟩
    rw [prep_eq]
    split
    exacts [.pure, .retry (.of_events (events p)) (attempt_calls h₀)]
  timed_draw := by
    have inst : Poly (budgeted enc) fun p => p.1.1 := Poly.weaken (Γ := instances enc) ⟨.inp, .sz⟩
    have dim := un_dim inst
    refine (Timed.ite (dim.toPoly.eq (.const 0)).weaken
      (.pure (Poly.pi_zero (.fin dim) (.const (0 : ℤ))).weaken⁺) ?_).congr fun _ => draw_eq.symm
    exact (timed_sampled h₁ hu Poly.var.weaken.weakenSub inst.weaken⁺ Poly.var.weakenSub).mono
      (fun _ => IntLat.one_le_TT _) fun _ => IntLat.one_le_TT _
  coins := hu

end Sampler

/-- The oracle of (Sampler), for two programs of the machine. -/
theorem IntLat.HypSampler.exists_good {A₀ A₁ C e₀ e} (h : HypSampler A₀ A₁ C e₀ e) :
    ∃ t₀ t₁ u, Runner A₀ t₀ ∧ Runner A₁ t₁ ∧ Coins u ∧ (Sampler.givenPair e₀ e t₀ t₁ u).Good :=
  have ⟨t₀, h₀⟩ := exists_runner A₀
  have ⟨t₁, h₁⟩ := exists_runner A₁
  have ⟨u, hu⟩ := exists_coins
  have ⟨_, formats⟩ := Sampler.exists_formats h
  ⟨t₀, t₁, u, h₀, h₁, hu, formats.good h₀ h₁ hu⟩

end QL
