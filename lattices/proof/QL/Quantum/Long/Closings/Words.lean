/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Long.Closings.Vegas
public import QL.Algo.Lattice.Data.Words
import Crypto.Words.Pack
import Crypto.Words.Memory

/-! # Matrices in machine words: how they are read from the input and written to the output -/

public section

namespace QL.Machine

theorem length_words_rat {κ r c : ℕ} (x : RatWord κ r c) : x.words.length = κ * (2 * (r * c)) := by
  rw [RatWord.words, List.length_append, length_toWords_mat, length_toWords_mat, ← Nat.mul_add, two_mul]

theorem mat_injective {κ r c : ℕ} : Function.Injective (MatrixInMemory.mat : MatrixInMemory κ r c → _) :=
  fun x y h => by
  rw [← Crypto.pack_blocks x, ← Crypto.pack_blocks y]
  refine congrArg _ (funext fun k => ?_)
  obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective k
  exact BitVec.toInt_inj.1 (congrFun₂ h p.1 p.2)

theorem mat_zero {κ r c : ℕ} : (0 : MatrixInMemory κ r c).mat = 0 := by
  ext i j; simp [MatrixInMemory.mat, Crypto.blocks]

end QL.Machine

namespace QL.Long

open Alg Machine MLWE
open Crypto (Prog Word toWords)

/-- The words `w` are at hand. -/
abbrev Reads (Γ : Ctx) (w : Γ.ι → List Word) : Prop := Poly Γ fun i => inputBits (w i).length (w i)

theorem abs_mat_le {k r c : ℕ} (y : MatrixInMemory k r c) (j l) : |y.mat j l| ≤ 2 ^ (64 * k) :=
  (abs_le.2 ⟨BitVec.le_toInt _, BitVec.toInt_lt.le⟩).trans (pow_le_pow_right₀ one_le_two (Nat.sub_le ..))

theorem ratMat_le {k r c : ℕ} (y : RatWord k r c) (j l) :
    (y.mat j l).den ≤ 2 ^ (64 * k) ∧ |y.mat j l| ≤ 2 ^ (64 * k) := by
  obtain zero | ne := eq_or_ne (y.2.mat j l) 0
  · simp [RatWord.mat, zero, Nat.one_le_two_pow]
  have one_le : (1 : ℚ) ≤ |(y.2.mat j l : ℚ)| := mod_cast Int.one_le_abs ne
  refine ⟨?_, (abs_div ..).trans_le ((div_le_self (abs_nonneg _) one_le).trans (mod_cast abs_mat_le y.1 j l))⟩
  have dvd : ((y.mat j l).den : ℤ) ∣ y.2.mat j l := by
    simpa only [Rat.divInt_eq_div] using! Rat.den_dvd (y.1.mat j l) (y.2.mat j l)
  exact_mod_cast (Int.le_of_dvd (abs_pos.2 ne) ((dvd_abs ..).2 dvd)).trans (abs_mat_le y.2 j l)

namespace Reads

variable {Γ : Ctx} {u v : Γ.ι → List Word} {k r c L : Γ.ι → ℕ}

theorem of_prefix (h : Poly Γ fun i => inputBits (L i) (v i)) (hu : PolyU Γ fun i => (u i).length)
    (pre : ∀ i, u i <+: v i) (le : ∀ i, (u i).length ≤ L i) : Reads Γ u :=
  (Poly.list_take_un ((Poly.un_const 64).un_mul hu) h).congr fun i => by
    obtain ⟨w, e⟩ := pre i
    rw [take_inputBits (le i), ← e, inputBits_length]
    simpa [inputBits] using inputBits_append rfl 0 w

theorem un_bits (h : Reads Γ u) : PolyU Γ fun i => bits (u i) :=
  h.un_length.congr fun _ => by simp [inputBits, bits, Crypto.wordBits]

private theorem un_front (h : Reads Γ fun i => u i ++ v i) (hn : PolyU Γ L) (e : ∀ i, (v i).length = L i) :
    PolyU Γ fun i => (u i).length :=
  ((h.un_bits.un_div (.const 64)).un_sub hn).congr fun i => by simp [bits, Crypto.wordBits, e]

/-- The last `n` words are split off. -/
theorem split (h : Reads Γ fun i => u i ++ v i) (hn : PolyU Γ L) (e : ∀ i, (v i).length = L i) :
    Reads Γ u ∧ Reads Γ v :=
  ⟨h.share fun h => of_prefix h (un_front h hn.weaken (e ·.1)) (fun _ => List.prefix_append ..) (by simp),
    h.share fun h => (Poly.list_drop_un ((Poly.un_const 64).un_mul (un_front h hn.weaken (e ·.1))) h).congr fun _ => by
      rw [List.length_append, inputBits_append rfl, List.drop_left' (Tape.length_unpack _)]⟩

variable (hk : PolyU Γ k) (hr : PolyU Γ r) (hc : PolyU Γ c)
include hk hr hc

theorem ints {y : ∀ i, MatrixInMemory (k i) (r i) (c i)} (h : Reads Γ fun i => toWords (y i)) :
    Poly Γ fun i => (y i).mat :=
  .resize_min (.finPi hr.bd (.finPi hc.bd (.int_abs_le_two_pow ((PBd.const 64).mul hk.bd))))
    (fun i => abs_mat_le (y i)) <| (Poly.matAt hk h (.un_const 0) hr hc).congr fun i => by
    simpa only [List.nil_append, List.append_nil] using
      matAt_of_infix (y i) [] [] (o := 0) rfl ((length_toWords_mat _).trans (by rw [zero_add])).ge

theorem mat {y : ∀ i, MatrixInMemory (k i) (r i) (c i)} (h : Reads Γ fun i => u i ++ toWords (y i)) :
    Reads Γ u ∧ Poly Γ fun i => (y i).mat :=
  (h.split (hk.un_mul (hr.un_mul hc)) fun _ => length_toWords_mat _).imp_right (ints hk hr hc)

theorem rats {y : ∀ i, RatWord (k i) (r i) (c i)} (h : Reads Γ fun i => (y i).words) :
    Poly Γ fun i => (y i).mat := by
  obtain ⟨front, denominators⟩ := mat hk hr hc h
  have numerators := ints hk hr hc front
  have bits := (PBd.const 64).mul hk.bd
  exact .resize_min (.finPi hr.bd (.finPi hc.bd (.rat bits bits))) (fun i => ratMat_le (y i)) <|
    .matrix_ext (.fin hr) (.fin hc) ((numerators.weaken.mapp Poly.var.fst Poly.var.snd).rat_intCast.rat_div
      (denominators.weaken.mapp Poly.var.fst Poly.var.snd).rat_intCast)

theorem rat {y : ∀ i, RatWord (k i) (r i) (c i)} (h : Reads Γ fun i => u i ++ (y i).words) :
    Reads Γ u ∧ Poly Γ fun i => (y i).mat := (h.split (by poly) fun _ => length_words_rat _).imp_right (rats hk hr hc)

omit hr in
theorem row {y : ∀ i, RatWord (k i) 1 (c i)} (h : Reads Γ fun i => u i ++ (y i).words) :
    Reads Γ u ∧ Poly Γ fun i => (y i).mat 0 :=
  (rat hk (.un_const 1) hc h).imp_right (·.matrix_app (.const _))

omit hr hc in
theorem num {y : ∀ i, RatWord (k i) 1 1} (h : Reads Γ fun i => u i ++ (y i).words) :
    Reads Γ u ∧ Poly Γ fun i => (y i).mat 0 0 :=
  have bits := (PBd.const 64).mul hk.bd
  (row hk (.un_const 1) h).imp_right fun hy => (hy.app (.const _)).resize_small (.rat bits bits) fun _ => ratMat_le ..

end Reads

/-- The entries can be written in `k` words. -/
@[expose] def Fit (k : ℕ) {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ) : Prop := ∀ i j, |A i j| < 2 ^ (64 * k - 1)

/-- Told `ps`, on `input`, the program `P` executes `t` and writes `w a` for its output `a`, with `k` words for an
entry. It runs at one of the `levels`. -/
@[expose]
def Spells (P : Prog Empty Empty) (ps : List ℕ) (input : List Word) (k : ℕ) {α : Type} {r c : ℕ} (t : Alg runSig α)
    (w : α → Matrix (Fin r) (Fin c) ℤ) (levels : Set ℕ := .univ) : Prop :=
  ∀ B, Sees B levels → Executes .empty ⊤ ps input P (t.Shown (display B)) fun (y : MatrixInMemory k r c) a =>
    y.mat = w a

/-- The program of `P` executes `t` and writes the result. -/
abbrev Writes (P : Source) (ps : List ℕ) (input : List Word) (k : ℕ) {r c : ℕ}
    (t : Alg runSig (Matrix (Fin r) (Fin c) ℤ)) (levels : Set ℕ := .univ) : Prop := Spells P.prog ps input k t id levels

/-- The same for a program that resumes its rounds. -/
abbrev Resumed.Writes (P : Resumed) (ps : List ℕ) (input : List Word) (k : ℕ) {r c : ℕ}
    (t : Alg runSig (Matrix (Fin r) (Fin c) ℤ)) (levels : Set ℕ := .univ) : Prop := Spells P.prog ps input k t id levels

theorem mat_written {k r c : ℕ} (pos : 1 ≤ k) {A : Matrix (Fin r) (Fin c) ℤ} (h : Fit k A) :
    MatrixInMemory.mat (κ := k) (word _ (rowsBits k (List.ofFn A))) = A := funext fun j => by
  rw [mat_word pos (List.forall_mem_ofFn_iff.2 h)]
  exact (show ∀ f : Fin r → Fin c → ℤ, (List.ofFn f).getD j 0 = f j by simp) A

/-- The text `u` shows what `t` shows, and its outputs spell those of `t`. -/
theorem Enacted.spells {P ps input u levels} {k r c : ℕ} (h : Enacted P ps input (k * (r * c)) u levels) {α : Type}
    {t : Alg runSig α} {w : α → Matrix (Fin r) (Fin c) ℤ} (le : ∀ B, Sees B levels → ∀ l o,
      u.Shown (display B) l (some o) → ∃ a, t.Shown (display B) l (some a) ∧
        MatrixInMemory.mat (κ := k) (word _ o) = w a) :
    Spells P ps input k t w levels :=
  fun B hB => (h B hB _ (mul_assoc ..).le).mono fun l o _ run result =>
    have ⟨a, shown, e⟩ := le B hB l o run; ⟨a, Behavior.to_loose shown, result ▸ e⟩

/-- The last line of the text writes the output as a matrix. -/
theorem Spells.of_map {P ps input levels} {k r c : ℕ} {α : Type} {t : Alg runSig α} {w : α → Matrix (Fin r) (Fin c) ℤ}
    (h : Spells P ps input k (t.bind fun a => .pure (w a)) id levels) : Spells P ps input k t w levels :=
  fun B hB => (h B hB).mono fun _ _ _ run result =>
    have ⟨a, shown, e⟩ := shown_map.1 run; ⟨a, Behavior.to_loose shown, result.trans e⟩

end QL.Long
