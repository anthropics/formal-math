/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.MLWE.Poly
public import QL.P01.Zero.Told
public import QL.P01.Zero.Trusted.Lists
import QL.P01.Decode.Lattice.VJ
import QL.P01.MLWE.Words

/-! # The end theorems on Module-LWE

The programs read `(q, A, b)`, run the algorithm of Theorem C (a), keep the solutions that are keys and write them. -/

public section

namespace QL.MLWE

open Euclid
open Machine hiding rowsOf

/-! ## An instance on the input -/

section
variable {a κ D m L : ℕ} {t} (x : InstanceWord κ D m (2 ^ a)) (hL : κ * (1 + m * D * 2 ^ a + m * 2 ^ a) ≤ L)
include hL

theorem onInstance_words {q : ℕ} (hx : x.1.mat 0 0 = q) (hq : 2 ≤ q) : onInstance a κ D m t (inputBits L x.words) =
    t q (matOfRows q x.2.1.mat) (reduceVector q (Negacyclic.ofRows x.2.2.mat)) := by
  obtain ⟨modulus, matrix, vector⟩ := matAt_inputBits x hL
  unfold onInstance
  dsimp only
  rw [modulus, matrix, vector, hx, Int.toNat_natCast, ite_eq_left (by exact_mod_cast hq)]

theorem onInstance_of_lt (hq : ¬2 ≤ x.1.mat 0 0) : onInstance a κ D m t (inputBits L x.words) = .pure [] := by
  rw [onInstance, ite_eq_right ((matAt_inputBits x hL).1 ▸ hq)]

end

theorem oracular_onInstance {Γ : Ctx} {a κ D m k : Γ.ι → ℕ} {x : Γ.ι → List Bool}
    {t : ∀ i (q : ℕ), Matrix (Fin (m i)) (Fin (D i)) (NegacyclicMod (2 ^ a i) q) →
      (Fin (m i) → NegacyclicMod (2 ^ a i) q) → Alg filtSig (List Bool)}
    (hn : PolyU Γ fun i => 2 ^ a i) (hκ : PolyU Γ κ) (hD : PolyU Γ D) (hm : PolyU Γ m) (hx : Poly Γ x)
    (ht : ∀ {R : Γ.ι → Prop} {q : (Γ.sub R).ι → ℕ} {A u}, (∀ p, 2 ≤ q p) → Poly (Γ.sub R) q → Poly (Γ.sub R) A →
      Poly (Γ.sub R) u → Oracular (Γ.sub R) (fun p => 2 ^ a p.1) (fun p => k p.1) (fun p => 1 + (2 ^ a p.1).log2)
        fun p => t p.1 (q p) (A p) (u p)) :
    Oracular Γ (fun i => 2 ^ a i) k (fun i => 1 + (2 ^ a i).log2)
      fun i => onInstance (a i) (κ i) (D i) (m i) (t i) (x i) := by
  have un (j : ℕ) : PolyU Γ fun _ => j := .const _
  have modulus : Poly Γ fun i => matAt (κ i) (x i) 0 1 1 0 0 :=
    (Poly.matAt hκ hx (un 0) (un 1) (un 1)).mapp (.const _) (.const _)
  have matrix := Poly.matOfRows modulus.int_toNat hD hm (.matAt hκ hx (un 1) (hm.un_mul hD) hn)
  have offset := (un 1).un_add ((hm.un_mul hD).un_mul hn)
  have target := Poly.modQ modulus.int_toNat (.cyc_ofRows (.matAt hκ hx offset hm hn))
  refine .ite ((Poly.const 2).int_le modulus) .nil ((un 1).un_add hn.toPoly.un_log2) (fun _ => Nat.le_add_right ..)
    (ht (fun p => ?_) modulus.int_toNat.weakenSub matrix.weakenSub target.weakenSub)
  omega

/-! ## The texts -/

variable {D m : ℕ}

/-- A bound `3^(J-1) ≥ (1 + 2/v_J)^(J-1)` for the length of the list. -/
@[expose] def listLen (γ : ℚ) : ℕ := 3 ^ (findJ γ - 1)

theorem listLen_eq_one {γ : ℚ} (h : 2 < γ) : listLen γ = 1 := by
  rw [listLen, findJ_eq (one_lt_two.trans h), leastJ_eq_one (by exact_mod_cast h), Nat.sub_self, pow_zero]

variable {C : ℚ} {a κ L : ℕ}

/-! ## What the texts write -/

private theorem IsList.keep_eq {n q : ℕ} [NeZero n] {γ₀ η ϱ : ℝ} {A b} {l : List (Sol n D m)} (hD : 1 ≤ D) (hγ : 0 < γ₀)
    (hC : (γ₀ * Real.exp (η / 3)) ^ (D + m) ≤ C) (hϱ : IsRadius q D m 1 γ₀ η ϱ)
    (h : IsList 1 ϱ (matOfRows q A) (reduceVector q (Negacyclic.ofRows b)) l) :
    {p | p ∈ keep C q l} = keys C q A b := by
  ext p
  simp only [keep, Set.mem_ofPred_eq, List.mem_filter, List.mem_map, decide_eq_true_eq, h.mem]
  constructor
  · rintro ⟨⟨s, ⟨solves, -⟩, rfl⟩, short⟩
    obtain ⟨secret, error⟩ := Prod.mk.inj (ofRows_rowsOf s)
    refine ⟨(isModuleSample_iff ..).2 ?_, short⟩
    rwa [secret, error]
  · intro key
    have in_ball := (normW_lt_of_mem_keys (by omega) hγ hC hϱ key).le
    exact ⟨⟨(Negacyclic.ofRows p.1, Negacyclic.ofRows p.2), ⟨(isModuleSample_iff ..).1 key.1, in_ball⟩,
      rowsOf_ofRows p⟩, key.2⟩

private theorem poly_keep {Γ : Ctx} {n : Γ.ι → ℕ} [∀ i, NeZero (n i)] {q : Γ.ι → ℤ}
    {l : ∀ i, List (Sol (n i) D m)} (C : ℚ) (hq : Poly Γ q) (hl : Poly Γ l) : Poly Γ fun i => keep C (q i) (l i) := by
  let Δ := Γ.ext (fun i => Pair D m (n i)) fun i p => p ∈ (l i).map rowsOf
  have norm : Poly Δ fun p => (keyNormSq p.2.1.1 p.2.1.2 : ℚ) ^ (D + m) :=
    (Poly.keyNormSq .var).rat_intCast.rat_pow (.const (UnaryNumber.mk (D + m)))
  have bound : Poly Δ fun p => (q p.1 : ℚ) ^ (2 * m) := hq.weaken.rat_intCast.rat_pow (.const (UnaryNumber.mk (2 * m)))
  exact .list_filter (hl.list_map Poly.var.rowsOf) (((Poly.const (C ^ 2)).rat_mul norm).rat_lt bound).decide

/-- `l` lists the keys of the instance `x`. -/
abbrev ListsKeys (C : ℚ) {n : ℕ} (x : InstanceWord κ D m n) (l : List (Pair D m n)) : Prop :=
  {p | p ∈ l} = keys C (x.1.mat 0 0) x.2.1.mat x.2.2.mat

/-- Keys fit the words of the input. -/
theorem keys_fit {n : ℕ} (hD : 1 ≤ D) (hC : 1 < C) {x : InstanceWord κ D m n}
    (hq : 1 ≤ x.1.mat 0 0) {p} (hp : p ∈ keys C (x.1.mat 0 0) x.2.1.mat x.2.2.mat) :
    (∀ i j, |p.1 i j| < 2 ^ (64 * κ - 1)) ∧ ∀ i j, |p.2 i j| < 2 ^ (64 * κ - 1) :=
  (abs_lt_of_mem_keys hC.le hq hp hD).imp (fun h i j => (h i j).trans (mat_lt ..)) fun h i j =>
    (h i j).trans (mat_lt ..)

/-- The program reads the words of the input and has room for `R` rows of output. -/
theorem room_le {R n : ℕ} (h : (1 + m * D + m + R) * (n + κ + 2) ^ 2 ≤ L) :
    κ * (1 + m * D * n + m * n) ≤ L ∧ matrixBits κ R n ≤ 64 * L := by
  refine ⟨le_trans ?_ h, (Nat.mul_assoc ..).trans_le (Nat.mul_le_mul_left 64 (le_trans ?_ h))⟩
  · have rows_le : 1 + m * D * n + m * n ≤ (1 + m * D + m + R) * (n + κ + 2) := by
      simp only [add_mul, mul_add]
      omega
    rw [sq, mul_left_comm]
    gcongr
    omega
  · rw [sq, mul_left_comm]
    gcongr <;> omega

private theorem quasi_le_quasiTime (K d c : ℕ) (hm : 1 ≤ m) {n : ℕ} (hκ : 1 ≤ κ) :
    Machine.quasi K d c n κ ≤ quasiTime K d c n (instanceBits κ D m n) := by
  have bits : n + κ + 2 ≤ instanceBits κ D m n := by
    have : 1 * n ≤ κ * m * n := Nat.mul_le_mul_right _ (Nat.mul_pos hκ hm)
    simp only [instanceBits, matrixBits, Crypto.wordBits, Nat.mul_assoc] at *
    omega
  unfold Machine.quasi quasiTime
  gcongr

private theorem poly_writeKey {Q : ℕ} (hQ : 1 ≤ Q) :
    Poly ((toldCtx Q).all fun p => List (Pair D m (2 ^ p.1.1.log2))) fun p => writeKey p.1.1.2.1 p.2.1 := by
  poly [toldCtx_κ, toldCtx_n, writeKey]

private theorem poly_writeList {Q : ℕ} (hQ : 1 ≤ Q) (ℓ : ℕ) :
    Poly ((toldCtx Q).all fun p => List (Pair D m (2 ^ p.1.1.log2))) fun p => writeList p.1.1.2.1 ℓ p.2.1 := by
  poly [toldCtx_κ, toldCtx_n, writeList]

/-- The radius of the list. -/
noncomputable abbrev keyRadius (D m q : ℕ) (C : ℚ) : ℝ := √(radiusSq q D m 1 (gammaOf C (D + m)) (etaOf C (D + m)))

/-- The matrix `A` is good: `nd_min(Λ_A) > γ₀ ϱ`. -/
@[expose] def GoodMatrix (C : ℚ) (q : ℕ) (A : Matrix (Fin (m * D)) (Fin (2 ^ a)) ℤ) : Prop :=
  .ofReal (gammaOf C (D + m) * keyRadius D m q C) < extendedMinNormalizedDet (latA 1 (matOfRows (D := D) q A))

/-- `(1 + 2/v_J)^(J-1) ≤ 3^(J-1)`, as `v_J > 1`. -/
private theorem le_listLen {γ : ℚ} (hγ : 1 < γ) :
    (1 + 2 / decodingRatio (leastListIndex γ)) ^ (leastListIndex γ - 1) ≤ listLen γ := by
  have one_lt : 1 < decodingRatio (leastListIndex γ) := one_lt_vJ (one_le_leastJ (mod_cast hγ))
  have base_le : 1 + 2 / decodingRatio (leastListIndex γ) ≤ 3 := by linarith [div_le_self two_pos.le one_lt.le]
  rw [listLen, findJ_eq hγ]
  push_cast
  gcongr

section
variable (hD : 1 ≤ D) (hm : 1 ≤ m) (hC : 1 < C)
include hD hm hC

theorem numbers_gammaOf {q : ℕ} (hq : 2 ≤ q) : Numbers D m q 1 1 (gammaOf C (D + m)) (etaOf C (D + m)) :=
  have ⟨hγ, hη, hη1, _⟩ := gammaOf_spec hC (k := D + m) (by omega)
  ⟨hD, hm, hq, le_rfl, by simp, hγ, hη, hη1⟩

/-- What the program writes: nothing, or `write` of the list of all keys; at a good `A` the latter, and the list is
short. -/
theorem sure_keysText {q : ℕ} (hq : 2 ≤ q) (x : InstanceWord κ D m (2 ^ a))
    (hL : κ * (1 + m * D * 2 ^ a + m * 2 ^ a) ≤ L) (hx : x.1.mat 0 0 = q) (write) :
    (keysText C a κ write (inputBits L x.words)).Sure filtAns fun y =>
      (y = [] ∨ ∃ l, y = write l ∧ ListsKeys C x l) ∧
      (GoodMatrix C q x.2.1.mat → ∃ l, y = write l ∧ l.length ≤ listLen (gammaOf C (D + m)) ∧ ListsKeys C x l) := by
  have : NeZero q := ⟨by omega⟩
  have num := numbers_gammaOf hD hm hC hq
  obtain ⟨-, -, -, pow_le, -⟩ := gammaOf_spec hC (k := D + m) (by omega)
  have all_keys {l}
      (hl : IsList 1 (keyRadius D m q C) (matOfRows q x.2.1.mat) (reduceVector q (Negacyclic.ofRows x.2.2.mat)) l) :
      ListsKeys C x (keep C q l) := by
    rw [ListsKeys, hx]
    exact hl.keep_eq hD (one_pos.trans num.one_lt_cast) pow_le num.isRadius
  rw [keysText, onInstance_words x hL hx hq]
  rintro _ ⟨y, out, rfl⟩
  refine ⟨?_, fun good => ?_⟩
  · have answer := listDecode_sure num y out
    rcases y with l | W
    exacts [.inr ⟨_, rfl, all_keys answer⟩, .inl rfl]
  · obtain ⟨l, rfl, hl, length_le⟩ := listDecode_list num good y out
    refine ⟨_, rfl, (List.length_filter_le ..).trans ?_, all_keys hl⟩
    rw [List.length_map]
    exact_mod_cast length_le.trans (le_listLen num.one_lt)

/-- On every input the program writes nothing or `write` of the list of all keys. -/
private theorem sure_keys (x : InstanceWord κ D m (2 ^ a)) (hL : κ * (1 + m * D * 2 ^ a + m * 2 ^ a) ≤ L) (write) :
    (keysText C a κ write (inputBits L x.words)).Sure filtAns fun y =>
      y = [] ∨ 1 ≤ x.1.mat 0 0 ∧ ∃ l, y = write l ∧ ListsKeys C x l := by
  by_cases hq : 2 ≤ x.1.mat 0 0
  · obtain ⟨q, modulus⟩ := Int.eq_ofNat_of_zero_le (zero_le_two.trans hq)
    exact (sure_keysText hD hm hC (by omega) x hL modulus write).mono fun y hy => hy.1.imp_right (⟨by omega, ·⟩)
  · rw [keysText, onInstance_of_lt x hL hq]
    exact .pure (.inl rfl)

/-- The queries and the time of the program, if `write` takes polynomial time. -/
private theorem oracular_keysText {Q : ℕ} (hQ : 1 ≤ Q) {write : ∀ a (_ : ℕ), List (Pair D m (2 ^ a)) → List Bool}
    (hw : Poly ((toldCtx Q).all fun p => List (Pair D m (2 ^ p.1.1.log2))) fun p => write _ p.1.1.2.1 p.2.1) :
    OracularTold Q (findK (D + m) (gammaOf C (D + m))) fun a κ => keysText C a κ (write a κ) := by
  refine oracular_onInstance (toldCtx_n hQ) (toldCtx_κ hQ) (.const (UnaryNumber.mk D)) (.const (UnaryNumber.mk m))
    told_bits
    fun two_le hq hA hu => oracular_listThen (toldCtx_n hQ).weakenSub hq hA hu (numbers_gammaOf hD hm hC le_rfl).one_lt
      (fun p => numbers_gammaOf hD hm hC (two_le p)) ?_
  poly [poly_keep]

/-- All matrices `A` but a fraction `2^(-n/k)` are good. -/
theorem count_le_of_good {q : ℕ} (ha : fromN (D + m) (etaOf C (D + m)) ≤ 2 ^ a) (hq : 2 ≤ q)
    (large : (7 * a + 20) ^ (3 * (D + m)) ≤ q) (small : q.log2 ^ 1 ≤ 2 ^ a)
    {p : (Fin (m * D) → Fin (2 ^ a) → Fin q) → Prop} (hp : ∀ A, GoodMatrix C q (.of fun i t => (A i t : ℕ)) → p A) :
    2 ^ 2 ^ a * Nat.card {A // ¬p A} ^ probK (etaOf C (D + m)) ≤ (q ^ (m * D * 2 ^ a)) ^ probK (etaOf C (D + m)) :=
  have num := numbers_gammaOf hD hm hC hq
  count_ndMin_le hD hm num.pos ha hq large (by simpa using small) num.isRadius _ fun A => not_lt.1 ∘ mt (hp A)

end

/-! ## The end theorems -/

variable {stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))} {x : QuasiProg}

section
variable (hD : 1 ≤ D) (hm : 1 ≤ m) (hC : 1 < C) (hs : Certifies stop) {R T : ℕ}
  {write : ∀ a (_ : ℕ), List (Pair D m (2 ^ a)) → List Bool}
  (hP : RunsTold stop (1 + m * D + m + R) x fun a κ => keysText C a κ (write a κ)) (hκ : 1 ≤ κ)
  (hT : x.steps (2 ^ a) κ ≤ T) (y : InstanceWord κ D m (2 ^ a))
include hD hm hC hs hP hκ hT

/-- Every branch of nonzero weight returns the zero word or `write` of the list of all keys. -/
private theorem out_keys : ∀ r ∈ runs x.prog [2 ^ a, κ] T y.words (matrixBits κ R (2 ^ a)), r.weight ≠ 0 →
    r.out = 0 ∨ 1 ≤ y.1.mat 0 0 ∧ ∃ l, r.out = word _ (write a κ l) ∧ ListsKeys C y l := by
  intro r hr occurs
  obtain ⟨input, output⟩ := room_le (hP.room (2 ^ a) κ)
  obtain zero | ⟨o, out, spelt⟩ := hP.out hκ hT hs output r hr occurs
  · exact .inl zero
  obtain rfl | ⟨pos, l, rfl, all_keys⟩ := sure_keys hD hm hC y input _ o out
  exacts [.inl (spelt.trans (word_nil _)), .inr ⟨pos, l, spelt, all_keys⟩]

/-- At a good `A` the program finds `write` of the list of all keys, which is short. -/
private theorem finds_keys {q : ℕ} (hq : 2 ≤ q) (modulus : y.1.mat 0 0 = q) (good : GoodMatrix C q y.2.1.mat)
    {found : BitVec (matrixBits κ R (2 ^ a)) → Prop}
    (h : ∀ l, l.length ≤ listLen (gammaOf C (D + m)) → ListsKeys C y l → found (word _ (write a κ l))) :
    Finds x.prog [2 ^ a, κ] T y.words found := by
  obtain ⟨input, output⟩ := room_le (hP.room (2 ^ a) κ)
  refine hP.finds hκ hT hs output ((sure_keysText hD hm hC hq y input modulus _).mono fun o ho => ?_)
  obtain ⟨l, rfl, short, all_keys⟩ := ho.2 good
  exact h l short all_keys

end

private theorem steps_le {Q t} (hP : RunsTold stop Q x t) (hm : 1 ≤ m) (n : ℕ) (hκ : 1 ≤ κ) :
    max (x.steps n κ) (x.steps n κ) ≤ quasiTime x.K x.d x.c n (instanceBits κ D m n) :=
  (max_self _).trans_le ((hP.fast n κ).trans (quasi_le_quasiTime _ _ _ hm hκ))

/-- The end statement for `D`, `m` and `C > 2^(D+m)`, of a program that carries out the paper's algorithm. -/
theorem moduleLWE_of (hD : 1 ≤ D) (hm : 1 ≤ m) (hs : Certifies stop) {C : ℕ} (hC : 2 ^ (D + m) < C)
    (hP : RunsTold stop (1 + m * D + m + (1 + (D + m))) x (keyText D m C)) :
    ModuleLWE D m x.prog x.steps x.steps C (fromN (D + m) (etaOf C (D + m))) 1 (3 * (D + m)) (probK (etaOf C (D + m)))
      x.K x.d x.c := by
  have large : (2 : ℚ) ^ (D + m) < C := by exact_mod_cast hC
  have one_lt : (1 : ℚ) < C := (one_le_pow₀ one_le_two).trans_lt large
  obtain ⟨-, -, -, -, two_lt⟩ := gammaOf_spec one_lt (k := D + m) (by omega)
  have writes {κ n} (hκ : 1 ≤ κ) {y : InstanceWord κ D m n} (pos : 1 ≤ y.1.mat 0 0) {p l}
      (all_keys : ListsKeys C y (p :: l)) : IsKeyWord (κ := κ) (word _ (writeKey κ (p :: l))) p.1 p.2 :=
    have ⟨secret, error⟩ := keys_fit hD one_lt pos (all_keys.le List.mem_cons_self)
    isKeyWord_keyBits hκ secret error
  refine ⟨?halts, fun n κ _ => steps_le hP hm n, ?never_wrong, ?returns_most⟩
  case halts =>
    rintro a _ κ T rfl hκ
    exact hP.halts hκ
  case never_wrong =>
    rintro a _ κ T rfl hκ hT y r hr occurs
    obtain zero | ⟨pos, _ | ⟨p, l⟩, spelt, all_keys⟩ := out_keys hD hm one_lt hs hP hκ hT y r hr occurs
    · exact .inl zero
    · exact .inl (spelt.trans (word_nil _))
    · exact .inr ⟨p.1, p.2, spelt ▸ writes hκ pos all_keys, (isKey_iff_mem_keys ..).2 (all_keys.le List.mem_cons_self)⟩
  case returns_most =>
    rintro a _ q rfl ha hq hM hL
    refine count_le_of_good hD hm one_lt ha hq hM hL fun A good κ T y s e hκ hT modulus matrix isKey => ?_
    refine finds_keys hD hm one_lt hs hP hκ hT y hq modulus (by rwa [Matrix.ext matrix]) fun l short all_keys => ?_
    have mem : (s, e) ∈ l := all_keys.ge (modulus ▸ (isKey_iff_mem_keys ..).1 isKey)
    obtain rfl : l = [(s, e)] := by
      obtain ⟨u, v, rfl⟩ := List.append_of_mem mem
      rw [listLen_eq_one (two_lt large)] at short
      obtain ⟨rfl, rfl⟩ : u = [] ∧ v = [] := by
        simp only [List.length_append, List.length_cons] at short
        exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
      rfl
    exact writes hκ (by omega) all_keys

/-- The end statement with lists, for `D`, `m` and `C > 1`, of a program that carries out the paper's algorithm. -/
theorem moduleLWEList_of (hD : 1 ≤ D) (hm : 1 ≤ m) (hC : 1 < C) (hs : Certifies stop)
    (hP : RunsTold stop (1 + m * D + m + (1 + listLen (gammaOf C (D + m)) * (1 + (D + m)))) x
      (listText D m C (listLen (gammaOf C (D + m))))) :
    ModuleLWEList D m x.prog x.steps x.steps C (listLen (gammaOf C (D + m))) (fromN (D + m) (etaOf C (D + m))) 1
      (3 * (D + m)) (probK (etaOf C (D + m))) x.K x.d x.c := by
  have spells {ℓ κ n} (hκ : 1 ≤ κ) {y : InstanceWord κ D m n} (pos : 1 ≤ y.1.mat 0 0) {l} (short : l.length ≤ ℓ)
      (all_keys : ListsKeys C y l) :
      ListWord.Spells (κ := κ) (ℓ := ℓ) (word _ (writeList κ ℓ l)) (keys C (y.1.mat 0 0) y.2.1.mat y.2.2.mat) := by
    rw [writeList, ite_eq_left short, ← all_keys]
    exact spells_listBits hκ short fun p hp => keys_fit hD hC pos (all_keys.le hp)
  refine ⟨?halts, fun n κ _ => steps_le hP hm n, ?never_wrong, ?lists_most⟩
  case halts =>
    rintro a _ κ T rfl hκ
    exact hP.halts hκ
  case never_wrong =>
    rintro a _ κ T rfl hκ hT y r hr occurs
    obtain zero | ⟨pos, l, spelt, all_keys⟩ := out_keys hD hm hC hs hP hκ hT y r hr occurs
    · exact .inl zero
    by_cases short : l.length ≤ listLen (gammaOf C (D + m))
    · exact .inr (spelt ▸ spells hκ pos short all_keys)
    · rw [writeList, ite_eq_right short, word_nil] at spelt
      exact .inl spelt
  case lists_most =>
    rintro a _ q rfl ha hq hM hL
    refine count_le_of_good hD hm hC ha hq hM hL fun A good κ T y hκ hT modulus matrix => ?_
    refine finds_keys hD hm hC hs hP hκ hT y hq modulus (by rwa [Matrix.ext matrix]) fun l short all_keys => ?_
    exact modulus ▸ spells hκ (by omega) short all_keys

/-- Module-LWE, one key, of programs that run the paper's algorithm. -/
theorem exists_moduleLWE (hs : Certifies stop) (D m C : ℕ) (hD : 1 ≤ D) (hm : 1 ≤ m) (hC : 2 ^ (D + m) < C) :
    ∃ᵈ x : QuasiProg, RunsTold stop (1 + m * D + m + (1 + (D + m))) x (keyText D m C) ∧
      ModuleLWE D m x.prog x.steps x.steps C (fromN (D + m) (etaOf C (D + m))) 1 (3 * (D + m)) (probK (etaOf C (D + m)))
        x.K x.d x.c := by
  have pos : 1 ≤ 1 + m * D + m + (1 + (D + m)) := by omega
  have one_lt : (1 : ℚ) < C := by exact_mod_cast Nat.one_le_two_pow.trans_lt hC
  obtain ⟨x, hx⟩ := exists_runsTold hs pos
    (oracular_keysText hD hm one_lt pos (write := fun _ κ => writeKey κ) (poly_writeKey pos))
  exact ⟨x, hx, moduleLWE_of hD hm hs hC hx⟩

/-- Module-LWE, the list of all keys, of programs that run the paper's algorithm. -/
theorem exists_moduleLWEList (hs : Certifies stop) (D m : ℕ) (C : ℚ) (hD : 1 ≤ D) (hm : 1 ≤ m) (hC : 1 < C) :
    ∃ᵈ x : QuasiProg,
      RunsTold stop (1 + m * D + m + (1 + listLen (gammaOf C (D + m)) * (1 + (D + m)))) x
        (listText D m C (listLen (gammaOf C (D + m)))) ∧
      ModuleLWEList D m x.prog x.steps x.steps C (listLen (gammaOf C (D + m))) (fromN (D + m) (etaOf C (D + m))) 1
        (3 * (D + m)) (probK (etaOf C (D + m))) x.K x.d x.c := by
  have pos : 1 ≤ 1 + m * D + m + (1 + listLen (gammaOf C (D + m)) * (1 + (D + m))) := by omega
  obtain ⟨x, hx⟩ := exists_runsTold hs pos (oracular_keysText hD hm hC pos
    (write := fun _ κ => writeList κ (listLen (gammaOf C (D + m)))) (poly_writeList pos _))
  exact ⟨x, hx, moduleLWEList_of hD hm hC hs hx⟩

end QL.MLWE
