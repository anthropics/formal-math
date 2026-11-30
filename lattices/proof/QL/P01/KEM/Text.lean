/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.KEM.Codec
public import QL.P01.MLWE.Oracle
public import QL.P01.Zero.Told
public import QL.P01.Zero.Trusted.Lists
import QL.Comb.List.Blocks

/-! # The common form of the programs for ML-KEM and ML-DSA, and the strings that they read -/

public section

namespace QL.KEM

open MLWE Machine

/-! ## The common form

Read `q`, `ζ` and a string, run the algorithm of Theorem C (a) on a decoded instance, keep the first member of the list
that passes a test, write an output computed from it. -/

section

variable {n q d m : ℕ} {test : Sol n d m → Prop} {out : Sol n d m → List Bool}

theorem pick_cases (l : List (Sol n d m)) :
    (pick test l = none ∧ ∀ p ∈ l, ¬test p) ∨ ∃ p, test p ∧ pick test l = some p := by
  unfold pick
  cases e : l.find? _ with
  | none => exact .inl ⟨rfl, by simpa using e⟩
  | some p => exact .inr ⟨p, by simpa using List.find?_some e, rfl⟩

variable [NeZero n] {T : Prop} [Decidable T] {A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)}
  {u : Fin m → NegacyclicMod n q} {ωsq γ₀ η : ℚ}

theorem listPick_sound : (listPick T A u ωsq γ₀ η test out).Sure filtAns fun l =>
    l = [] ∨ T ∧ ∃ p, test p ∧ l = out p ++ [true] := by
  unfold listPick
  split_ifs with hT
  · refine .step_bind (.bind (P := fun _ => True) (fun _ _ => trivial) fun y _ => .step_bind (.step ?_))
    rcases y with l | _
    · obtain ⟨e, -⟩ | ⟨p, hp, e⟩ := pick_cases (test := test) l <;> rw [Sum.elim_inl, e]
      exacts [.inl rfl, .inr ⟨hT, p, hp, rfl⟩]
    · exact .inl rfl
  · exact .pure (.inl rfl)

theorem listPick_complete (hT : T) {p₀ : Sol n d m} (h : (listDecode A u ωsq γ₀ η).Sure filtAns (Contains γ₀ p₀))
    (h₀ : test p₀) : (listPick T A u ωsq γ₀ η test out).Sure filtAns fun l => ∃ p, test p ∧ l = out p ++ [true] := by
  rw [listPick, ite_eq_left hT]
  refine .step_bind (.bind h ?_)
  rintro _ ⟨l, rfl, hl, -⟩
  obtain ⟨p, hp, e⟩ := (pick_cases l).resolve_left fun h => h.2 _ hl h₀
  exact .step_bind (.step ⟨p, hp, by rw [Sum.elim_inl, e]⟩)

end

/-- The text asks few queries of rank at most `r` and takes quasi-polynomial time, wherever its arguments are
computed. -/
@[expose] def Text.Reduces (t : Text) (r : ℕ) : Prop :=
  ∀ {Γ : Ctx} {a q : Γ.ι → ℕ} {ζ : ∀ i, ZMod (q i)} {b : Γ.ι → List Bool}, PolyU Γ (fun i => 2 ^ a i) →
    Poly Γ q → Poly Γ ζ → Poly Γ b →
      Oracular Γ (fun i => 2 ^ a i) (fun _ => r) (fun i => 1 + (2 ^ a i).log2) fun i => t (a i) (q i) (ζ i) (b i)

/-- An object that is used several times is computed once. -/
theorem _root_.QL.Oracular.share {Γ : Ctx} {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {n k q₀ : Γ.ι → ℕ}
    {t : ∀ i, Alg filtSig (α i)} {b : ∀ i, β i} (hb : Poly Γ b)
    (h : Poly (Γ.ext β fun i x => x = b i) (fun p => b p.1) → Oracular (Γ.ext β fun i x => x = b i) (fun p => n p.1)
      (fun p => k p.1) (fun p => q₀ p.1) fun p => t p.1) : Oracular Γ n k q₀ t :=
  ((h (Poly.var.congr fun p => p.2.2)).le (Ctx.Le.refl.cut (P := fun i x => x = b i) hb fun _ => rfl) :)

/-- What `listPick` does if its condition holds. -/
noncomputable abbrev picking {n q d m : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q))
    (u : Fin m → NegacyclicMod n q) (ωsq γ₀ η : ℚ) (test : Sol n d m → Prop) (out : Sol n d m → List Bool) :
    Alg filtSig (List Bool) :=
  listPick True A u ωsq γ₀ η test out

section

variable {k d : ℕ} {ωsq γ₀ η : ℚ} {Γ : Ctx} {a q : Γ.ι → ℕ}
  {A : ∀ i, Matrix (Fin k) (Fin d) (NegacyclicMod (2 ^ a i) (q i))} {u : ∀ i, Fin k → NegacyclicMod (2 ^ a i) (q i)}
  {test : ∀ i, Sol (2 ^ a i) d k → Prop} {out : ∀ i, Sol (2 ^ a i) d k → List Bool} (hn : PolyU Γ fun i => 2 ^ a i)
include hn

theorem oracular_picking (hγ : 1 < γ₀) (num : ∀ i, Numbers d k (q i) √ωsq ωsq γ₀ η) (hq : Poly Γ q) (hA : Poly Γ A)
    (hu : Poly Γ u) (ht : Poly (Γ.all fun i => Sol (2 ^ a i) d k) fun p => test p.1 p.2.1)
    (ho : Poly (Γ.all fun i => Sol (2 ^ a i) d k) fun p => out p.1 p.2.1) :
    Oracular Γ (fun i => 2 ^ a i) (fun _ => findK (d + k) γ₀) (fun i => 1 + (2 ^ a i).log2)
      fun i => picking (A i) (u i) ωsq γ₀ η (test i) (out i) := by
  have decode := oracular_fixed hn hq hA hu hγ num
  simp only [listPick, ↓reduceIte]
  refine
    { decode with
      brisk := .step_share (hA.mk hu) fun x => (oracular_fixed hn.weaken hq.weaken x.fst x.snd hγ
        fun p => num p.1).brisk.bind (.bind (.step _ ?_) (.step _ ?_))
      within p := .step_bind ((decode.within p).bind fun _ _ => .bind .step fun _ _ => .step) }
  all_goals poly [pick]

/-- The condition is tested first; what is decoded from the input may then be held for the rest of the program. -/
theorem oracular_listPick {T : Γ.ι → Prop} [∀ i, Decidable (T i)] {r : ℕ} (hT : Poly Γ T)
    (h : Oracular (Γ.sub T) (fun p => 2 ^ a p.1) (fun _ => r) (fun p => 1 + (2 ^ a p.1).log2)
      fun p => picking (A p.1) (u p.1) ωsq γ₀ η (test p.1) (out p.1)) :
    Oracular Γ (fun i => 2 ^ a i) (fun _ => r) (fun i => 1 + (2 ^ a i).log2)
      fun i => listPick (T i) (A i) (u i) ωsq γ₀ η (test i) (out i) := by
  simp only [listPick, ↓reduceIte] at h
  exact .ite hT .nil (QL.Poly.un_add (.const (UnaryNumber.mk 1)) hn.toPoly.un_log2) (fun _ => Nat.le_add_right ..) h

end

/-- A number of bits that suffices for the strings that are read and written. -/
@[expose] def bitRoom (k n q : ℕ) : ℕ := (k + 2) * (k * (n * q.size)) + 64 * ((k + 1) * n + 1) + q.size

variable {stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))}

variable (stop) in
/-- The program of `P`, told `n` and `κ`, carries out `t` in quasi-polynomial time, its queries being answered as in
Corollary 9.11, and reads enough words for rank `k`. -/
abbrev Serves (k : ℕ) (P : QuasiProg) (t : Text) : Prop := RunsTold stop ((k + 2) ^ 2) P t.onInput

theorem exists_serves (hs : Certifies stop) (k : ℕ) {r : ℕ} {t : Text} (h : t.Reduces r) :
    ∃ᵈ P : QuasiProg, Serves stop k P t :=
  have pos : 1 ≤ (k + 2) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
  have hκ := toldCtx_κ pos
  have num (j : ℕ) := (QL.Poly.list_take_un ((QL.Poly.un_const 64).un_mul hκ) (QL.Poly.list_drop_un
    (((QL.Poly.un_const 64).un_mul hκ).un_mul (.un_const j)) told_bits)).nat_ofBits
  exists_runsTold hs pos (t := t.onInput) (h (toldCtx_n pos) (num 0) ((num 0).zmod_natCast (num 1))
    (by poly [told_bits]))

namespace Serves

variable {k : ℕ} {P : QuasiProg} {t : Text} (hP : Serves stop k P t)
include hP

private theorem room_le (n κ : ℕ) (x : List Crypto.Word) :
    128 * κ + bitRoom k n (modulus κ x) ≤ 64 * P.source.words [n, κ] := by
  have h₁ : (k + 2) * (k * (n * (modulus κ x).size)) ≤ (k + 2) * (k * (n * (64 * κ))) := by
    gcongr
    exact size_modulus_le
  have h₂ : (k + 2) * k * (n * κ) + ((k + 1) * n + 1 * (3 * κ + 1)) ≤
      (k + 2) ^ 2 * (n * κ) + ((k + 2) ^ 2 * n + (k + 2) ^ 2 * (3 * κ + 1)) := by
    gcongr <;> nlinarith
  have h₃ : (k + 2) ^ 2 * (n * κ + (n + (3 * κ + 1))) ≤ (k + 2) ^ 2 * (n + κ + 2) ^ 2 := by
    gcongr
    nlinarith
  have h₄ := hP.room n κ
  have h₅ : (modulus κ x).size ≤ 64 * κ := size_modulus_le
  rw [bitRoom]
  linarith

private theorem onInput_eq (a n κ : ℕ) (x : List Crypto.Word) : t.onInput a κ (P.source.reads [n, κ] x) =
    t a (modulus κ x) (root κ x) ((P.source.reads [n, κ] x).drop (128 * κ)) := by
  have := hP.room_le n κ x
  rw [← numAt_zero (L := P.source.words [n, κ]) (by omega), ← numAt_one (L := P.source.words [n, κ]) (by omega)]
  rfl

variable (hc : Certifies stop) {a κ T r : ℕ} {x : List Crypto.Word}
  (hκ : 1 ≤ κ) (hT : P.steps (2 ^ a) κ ≤ T)
include hc hκ hT

/-- If every output of the text on a long string is empty or is a good output for a part at its beginning, the program
is never wrong. -/
theorem never_wrong {good : List Bool → List Bool → Prop} (hr : r + 1 ≤ bitRoom k (2 ^ a) (modulus κ x))
    (h : ∀ b : List Bool, bitRoom k (2 ^ a) (modulus κ x) ≤ b.length →
      (t a (modulus κ x) (root κ x) b).Sure filtAns fun l =>
      l = [] ∨ ∃ g o, g <+: b ∧ o.length = r ∧ good g o ∧ l = o ++ [true]) :
    ∀ y ∈ runs P.prog [2 ^ a, κ] T x (r + 1), y.weight ≠ 0 →
      y.out = 0 ∨ ∃ g o, good g o ∧ Holds κ x g ∧ Writes y.out o := by
  intro y hy occurs
  have fits := hP.room_le (2 ^ a) κ x
  obtain e | ⟨l, hl, e⟩ := hP.out hκ hT hc (by omega) y hy occurs
  · exact .inl e
  rw [hP.onInput_eq] at hl
  obtain rfl | ⟨g, o, hg, ho, h', rfl⟩ := h _ (by simp [Source.reads, inputBits]; omega) l hl
  · exact .inl (e.trans (word_nil _))
  · refine .inr ⟨g, o, h', (holds_iff_prefix ?_).2 hg, e ▸ writes_word (by rw [ho])⟩
    have := hg.length_le
    simp only [Source.reads, inputBits, List.length_drop, List.length_ofFn] at this
    omega

/-- If every output of the text on a string that begins with `g` is good, the program finds a good output. -/
theorem finds_of_prefix {q : ℕ} {ζ : ZMod q} {g : List Bool} {good : BitVec (r + 1) → Prop} (hq : modulus κ x = q)
    (hζ : root κ x = ζ) (hx : Holds κ x g) (hr : r + 1 ≤ bitRoom k (2 ^ a) q) (hg : g.length ≤ bitRoom k (2 ^ a) q)
    (h : ∀ b, g <+: b → (t a q ζ b).Sure filtAns fun l =>
      ∃ o, o.length = r ∧ (∀ y, Writes y o → good y) ∧ l = o ++ [true]) : Finds P.prog [2 ^ a, κ] T x good := by
  subst hq hζ
  have fits := hP.room_le (2 ^ a) κ x
  refine hP.finds hκ hT hc (by omega) ?_
  rw [hP.onInput_eq]
  refine (h _ ((holds_iff_prefix (by omega)).1 hx)).mono ?_
  rintro _ ⟨o, ho, h', rfl⟩
  exact h' _ (writes_word (by rw [ho]))

end Serves

/-! ## The strings that the programs for ML-KEM and ML-DSA read. -/

variable {k n q du dv : ℕ} {b ek ct : List Bool}

@[simp] theorem length_encrypt [NeZero n] {η₁ η₂ : ℕ} {ζ : ZMod q} {m : Fin n → Bool} {r : EncCoins n k η₁ η₂} :
    (encrypt du dv ζ ek m r).length = k * (n * du) + n * dv := by
  rw [encrypt, List.length_append, List.length_flatMap_ofFn fun _ => length_byteEncode _, length_byteEncode]

theorem succ_le_room : n + 1 ≤ bitRoom k n q := by
  rw [bitRoom]
  nlinarith [Nat.zero_le (k * n), Nat.zero_le ((k + 2) * (k * (n * q.size)))]

theorem key_le_room : (k + 1) * (k * (n * q.size)) ≤ bitRoom k n q ∧ k * (n * q.size) + 1 ≤ bitRoom k n q := by
  rw [bitRoom]
  constructor <;> nlinarith [Nat.zero_le (k * (n * q.size)), Nat.zero_le (k * (k * (n * q.size))),
    Nat.zero_le ((k + 1) * n)]

private theorem given_fits (hu : du ≤ q.size) (hv : dv ≤ 64) :
    q.size + (k + 1) * (k * (n * q.size)) + (k * (n * du) + n * dv) ≤ bitRoom k n q := by
  have h₁ : k * (n * du) ≤ k * (n * q.size) := by gcongr
  have h₂ : n * dv ≤ n * 64 := by gcongr
  rw [bitRoom]
  nlinarith [Nat.zero_le (k * n)]

theorem length_given_le (hek : ek.length = (k + 1) * (k * (n * q.size))) (hc : ct.length = k * (n * du) + n * dv)
    (hu : du ≤ q.size) (hv : dv ≤ 64) : (given q du ek ct).length ≤ bitRoom k n q := by
  simpa [given, hek, hc, add_assoc] using given_fits hu hv

/-- How the three parts are read. -/
theorem read_given (hb : given q du ek ct <+: b) (hu : du ≤ q.size) (hek : ek.length = (k + 1) * (k * (n * q.size)))
    (hc : ct.length = k * (n * du) + n * dv) :
    givenDu q b = du ∧ givenKey k n q b = ek ∧ givenCipher k n q dv b = ct := by
  obtain ⟨t, rfl⟩ := hb
  have l : ((List.range q.size).map du.testBit).length = q.size := by simp
  simp only [given, List.append_assoc]
  have e : givenDu q ((List.range q.size).map du.testBit ++ (ek ++ (ct ++ t))) = du := by
    rw [givenDu, List.take_left' l, natOfBits_map_testBit (hu.trans_lt Nat.lt_two_pow_self)]
  exact ⟨e, by rw [givenKey, List.drop_left' l, List.take_left' hek],
    by rw [givenCipher, e, ← List.drop_drop, List.drop_left' l, List.drop_left' hek, List.take_left' hc]⟩

/-- A string that is long enough begins with the three parts. -/
theorem given_prefix (hb : bitRoom k n q ≤ b.length) (hu : givenDu q b ≤ q.size) (hv : dv ≤ 64) :
    (givenKey k n q b).length = (k + 1) * (k * (n * q.size)) ∧
      (givenCipher k n q dv b).length = k * (n * givenDu q b) + n * dv ∧
        given q (givenDu q b) (givenKey k n q b) (givenCipher k n q dv b) <+: b := by
  have fits := (given_fits hu hv).trans hb
  have l : (b.take q.size).length = q.size := by simp; omega
  refine ⟨by simp [givenKey]; omega, by simp [givenCipher]; omega, ?_⟩
  have e := map_testBit_natOfBits (l := b.take q.size)
  rw [l] at e
  rw [given, givenDu, e, givenKey, givenCipher, ← List.take_add, ← List.take_add]
  exact List.take_prefix ..

end QL.KEM
