/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.KEM.Text
import QL.P01.MLWE.Poly
import QL.Data.Index.Strings
import QL.P01.KEM.NTT
import QL.Num.Bits.Basic
import QL.Poly.Tactic.Reuse.Keep

/-! The codecs, the NTTs and the tests of the programs take polynomial time; the queries and the time of the
programs. -/

public section

namespace QL.KEM

open MLWE Machine

private theorem toNat_reverse (w j : ℕ) :
    (BitVec.ofNat w j).reverse.toNat = natOfBits ((List.range w).map j.testBit).reverse := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [testBit_natOfBits, BitVec.testBit_toNat, BitVec.getLsbD_reverse, BitVec.getMsbD, BitVec.getLsbD_ofNat]
  by_cases h : i < w
  · simp [h, List.getD_eq_getElem?_getD, show w - 1 - i < w by omega]
  · simp [h, List.getD_eq_getElem?_getD]

namespace Poly

open QL.Poly

variable {Γ : Ctx} {n q k l d : Γ.ι → ℕ} {x b : Γ.ι → List Bool}

@[poly] theorem bits {a : Γ.ι → ℕ} (hd : PolyU Γ d) (ha : Poly Γ a) :
    Poly Γ fun i => (List.range (d i)).map (a i).testBit := by
  poly

@[poly] theorem byteDecode (hn : PolyU Γ n) (hd : PolyU Γ d) (hb : Poly Γ b) :
    Poly Γ fun i => (byteDecode (d i) (b i) : Fin (n i) → ℕ) := by poly [KEM.byteDecode]

derive_poly firstPart byteEncode
derive_poly encodeVec given unary n

@[poly] theorem compress {z : ∀ i, ZMod (q i)} (hd : PolyU Γ d) (hz : Poly Γ z) :
    Poly Γ fun i => compress (d i) (z i) := by
  poly [KEM.compress]

derive_poly decompress Near CoefLe

variable [∀ i, NeZero (q i)] {ζ : ∀ i, ZMod (q i)} {f g : ∀ i, Arr (n i) (q i)} {s : ∀ i, Fin (k i) → Fin (n i) → ℤ}
  {t : ∀ i, Fin (k i) → Arr (n i) (q i)} {A : ∀ i, Fin (k i) → Fin (k i) → Arr (n i) (q i)}

/-- A residue class is not longer than its modulus. -/
theorem res {z : ∀ i, ZMod (q i)} (hq : Poly Γ q) (hz : Poly Γ z) : Poly Γ z :=
  hz.resize_small (.zmod hq) fun _ => trivial

@[poly] theorem decodeVec (hn : PolyU Γ n) (hk : PolyU Γ k) (hq : Poly Γ q) (hb : Poly Γ b) :
    Poly Γ fun i => (decodeVec (b i) : Fin (k i) → Arr (n i) (q i)) := by
  have numbers : Poly Γ fun i => (KEM.firstPart (q i).size (b i) : Fin (k i) → Fin (n i) → ℕ) := by poly
  refine .congr (a := fun i j l => (KEM.firstPart (q i).size (b i) j l : ZMod (q i)))
    (.resize_small ?_ (.finPi hk.bd (.finPi hn.bd (.zmod hq))) fun _ _ _ => trivial) fun _ => rfl
  poly

derive_poly decodeMat given fixed o

omit [∀ i, NeZero (q i)] in
@[poly] theorem entry [∀ i, NeZero (n i)] {j : Γ.ι → ℕ} (hf : Poly Γ f) (hj : Poly Γ j) :
    Poly Γ fun i => (f i).at (j i) := by
  poly [Arr.at]

@[poly] theorem gamma {j : Γ.ι → ℕ} (hn : PolyU Γ n) (hζ : Poly Γ ζ) (hj : Poly Γ j) :
    Poly Γ fun i => gamma (n i) (ζ i) (j i) :=
  res hζ.zmod_modulus (hζ.zmod_pow' (((const 2).nat_mul ((bits (by poly) hj).list_reverse.nat_ofBits.congr
    fun _ => (toNat_reverse ..).symm)).nat_add (const 1)))

variable [∀ i, NeZero (n i)]

private theorem evalAt (hn : PolyU Γ n) (hq : Poly Γ q) (hf : Poly Γ f) (hg : Poly Γ g) :
    Poly Γ fun i (l : Fin (n i)) => ∑ j ∈ Finset.range (n i / 2), (f i).at (2 * j + l % 2) * g i l ^ j := by
  refine .resize_small ?_ (.finPi hn.bd (.zmod hq)) fun _ _ => trivial
  poly

/-- The roots `γᵢ` are formed once. -/
@[poly] theorem ntt (hn : PolyU Γ n) (hζ : Poly Γ ζ) (hf : Poly Γ f) : Poly Γ fun i => ntt (ζ i) (f i) :=
  evalAt hn hζ.zmod_modulus hf (g := fun i l => KEM.gamma (n i) (ζ i) (l / 2)) (by poly)

private theorem interpolate (hn : PolyU Γ n) (hq : Poly Γ q) (hf : Poly Γ f) (hg : Poly Γ g) :
    Poly Γ fun i (l : Fin (n i)) => ((n i / 2 : ℕ) : ZMod (q i))⁻¹ *
      ∑ j ∈ Finset.range (n i / 2), (f i).at (2 * j + l % 2) * (g i).at j ^ (l.1 / 2) := by
  refine .resize_small ?_ (.finPi hn.bd (.zmod hq)) fun _ _ => trivial
  poly

/-- So are their inverses. -/
@[poly] theorem nttInv (hn : PolyU Γ n) (hζ : Poly Γ ζ) (hf : Poly Γ f) : Poly Γ fun i => nttInv (ζ i) (f i) := by
  have hq := hζ.zmod_modulus
  refine (interpolate hn hq hf (g := fun i l => (KEM.gamma (n i) (ζ i) l)⁻¹) (by poly)).congr fun i => ?_
  refine funext fun l => congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
  rw [Arr.at, Arr.at, Fin.val_ofNat, Nat.mod_eq_of_lt ((Finset.mem_range.1 hj).trans_le (Nat.div_le_self ..))]

@[poly] theorem multiplyNTTs (hn : PolyU Γ n) (hζ : Poly Γ ζ) (hf : Poly Γ f) (hg : Poly Γ g) :
    Poly Γ fun i => multiplyNTTs (ζ i) (f i) (g i) := by
  have hq := hζ.zmod_modulus
  refine .resize_small ?_ (.finPi hn.bd (.zmod hq)) fun _ _ => trivial
  poly [KEM.multiplyNTTs, baseCaseMultiply]

@[poly] theorem dot {u : ∀ i, Fin (k i) → Arr (n i) (q i)} (hn : PolyU Γ n) (hk : PolyU Γ k) (hζ : Poly Γ ζ)
    (ht : Poly Γ t) (hu : Poly Γ u) :
    Poly Γ fun i => ∑ j, KEM.multiplyNTTs (ζ i) (t i j) (u i j) := by
  have hq := hζ.zmod_modulus
  refine .resize_small ?_ (.finPi hn.bd (.zmod hq)) fun _ _ => trivial
  poly

derive_poly mulVecNTT nttVec given unary n, unary k

omit [∀ i, NeZero (q i)] in
@[poly] theorem polys (ht : Poly Γ t) : Poly Γ fun i => polys (t i) := by
  poly [KEM.polys]

omit [∀ i, NeZero (q i)] in
@[poly] theorem matOf {inv : ∀ i, Arr (n i) (q i) → Arr (n i) (q i)} {A : ∀ i, Fin (k i) → Fin (l i) → Arr (n i) (q i)}
    (h : Poly (Γ.all fun i => Arr (n i) (q i)) fun p => inv p.1 p.2.1) (hA : Poly Γ A) :
    Poly Γ fun i => matOf (inv i) (A i) := by poly [KEM.matOf]

derive_poly rows

theorem received (hn : PolyU Γ n) (hk : PolyU Γ k) (hq : Poly Γ q) (hd : PolyU Γ d)
    (first : Poly Γ fun i => (KEM.firstPart (d i) (b i) : Fin (k i) → Fin (n i) → ℕ)) :
    Poly Γ fun i => (received (q i) (d i) (b i) : Fin (k i) → NegacyclicMod (n i) (q i)) := by
  refine polys (.resize_small ?_ (.finPi hk.bd (.finPi hn.bd (.zmod hq))) fun _ _ _ => trivial)
  poly

variable (hn : PolyU Γ n) (hk : PolyU Γ k) (hζ : Poly Γ ζ)
include hn hk hζ

section Decoded

variable (matrix : Poly Γ fun i => (KEM.decodeMat 1 (b i) : Fin (k i) → Fin (k i) → Arr (n i) (q i)))
  (vector : Poly Γ fun i => (KEM.decodeVec (b i) : Fin (k i) → Arr (n i) (q i)))
  (transform : Poly Γ fun i => KEM.nttVec (ζ i) (s i))

include matrix in
theorem explains (η₁ : ℕ) {e : ∀ i, Fin (k i) → Fin (n i) → ℤ} (hb : Poly Γ b) (hs : Poly Γ s) (he : Poly Γ e) :
    Poly Γ fun i => Explains η₁ (ζ i) (b i) (s i) (e i) := by
  have hq := hζ.zmod_modulus
  poly [Explains, ekOf]

include matrix transform in
private theorem maskVec : Poly Γ fun i => maskVec (ζ i) (b i) (s i) := by
  have hq := hζ.zmod_modulus
  have product : Poly Γ fun i => mulVecNTT (ζ i) (fun j l => decodeMat 1 (b i) l j) (nttVec (ζ i) (s i)) := by poly
  poly [KEM.maskVec]

include vector transform in
theorem mask : Poly Γ fun i => mask (ζ i) (b i) (s i) := nttInv hn hζ (dot hn hk hζ vector transform)

omit hk [∀ i, NeZero (q i)] in
/-- The message, from the mask and the numbers that the second part of the ciphertext holds. -/
theorem message (dv : ℕ) (masked : Poly Γ fun i => KEM.mask (ζ i) (b i) (s i))
    (numbers : Poly Γ fun i => (KEM.byteDecode dv (x i) : Fin (n i) → ℕ)) :
    Poly Γ fun i => message dv (ζ i) (b i) (x i) (s i) := by
  have hq := hζ.zmod_modulus
  poly [KEM.message]

include matrix vector in
theorem opens (η₁ η₂ dv : ℕ) (hd : PolyU Γ d) (hs : Poly Γ s)
    (first : Poly Γ fun i => (KEM.firstPart (d i) (x i) : Fin (k i) → Fin (n i) → ℕ))
    (numbers : Poly Γ fun i => (KEM.byteDecode dv ((x i).drop (k i * (n i * d i))) : Fin (n i) → ℕ)) :
    Poly Γ fun i => Opens η₁ η₂ (d i) dv (ζ i) (b i) (x i) (s i) := by
  have hq := hζ.zmod_modulus
  have transform : Poly Γ fun i => nttVec (ζ i) (s i) := by poly
  have product := maskVec hn hk hζ matrix transform
  have masked := mask hn hk hζ vector transform
  have sent := message hn hζ dv masked numbers
  poly [Opens]

end Decoded

end Poly

variable {k η₁ η₂ dv : ℕ} {ωsq γ₀ η : ℚ}

section

variable {Γ : Ctx} {a q du : Γ.ι → ℕ} [∀ i, NeZero (q i)] {ζ : ∀ i, ZMod (q i)} {ek c : Γ.ι → List Bool}
  (hn : PolyU Γ fun i => 2 ^ a i) (hq : Poly Γ q) (hζ : Poly Γ ζ) (he : Poly Γ ek) (hγ : 1 < γ₀)
include hn hq hζ he hγ

/-- The matrix of the key is decoded once, for the instance and for the tests of all members of the list. -/
private theorem oracular_key (num : ∀ i, Numbers k k (q i) √(1 : ℚ) 1 γ₀ η) :
    Oracular Γ (fun i => 2 ^ a i) (fun _ => findK (k + k) γ₀) (fun i => 1 + (2 ^ a i).log2) fun i =>
      picking (n := 2 ^ a i) (d := k) (m := k) (matOf (nttInv (ζ i)) (decodeMat 1 (ek i)))
        (polys (nttInv (ζ i) ∘ decodeVec (ek i))) 1 γ₀ η (fun p => Explains η₁ (ζ i) (ek i) (rows p.1) (rows p.2))
        fun p => encodeVec (nttVec (ζ i) (rows p.1)) := by
  have matrix : Poly Γ fun i => (decodeMat 1 (ek i) : Fin k → Fin k → Arr (2 ^ a i) (q i)) := by poly
  refine .share matrix ?_
  keep matrix
  exact oracular_picking hn hγ num hq (by poly) (by poly)
    (Poly.explains hn.weaken (.un_const k) hζ.weaken matrix.weaken η₁ he.weaken (by poly) (by poly)) (by poly)

/-- The key and the ciphertext are decoded once. -/
private theorem oracular_message (num : ∀ i, Numbers k k (q i) √ωsq ωsq γ₀ η) (hd : PolyU Γ du) (hc : Poly Γ c) :
    Oracular Γ (fun i => 2 ^ a i) (fun _ => findK (k + k) γ₀) (fun i => 1 + (2 ^ a i).log2) fun i =>
      picking (n := 2 ^ a i) (d := k) (m := k) (matOf (nttInv (ζ i)) fun j l => decodeMat 1 (ek i) l j)
        (received (q i) (du i) (c i)) ωsq γ₀ η (fun p => Opens η₁ η₂ (du i) dv (ζ i) (ek i) (c i) (rows p.1))
        fun p => .ofFn (message dv (ζ i) (ek i) ((c i).drop (k * (2 ^ a i * du i))) (rows p.1)) := by
  have matrix : Poly Γ fun i => (decodeMat 1 (ek i) : Fin k → Fin k → Arr (2 ^ a i) (q i)) := by poly
  have vector : Poly Γ fun i => (decodeVec (ek i) : Fin k → Arr (2 ^ a i) (q i)) := by poly
  have first : Poly Γ fun i => (firstPart (du i) (c i) : Fin k → Fin (2 ^ a i) → ℕ) := by poly
  have numbers : Poly Γ fun i => (byteDecode dv ((c i).drop (k * (2 ^ a i * du i))) : Fin (2 ^ a i) → ℕ) := by poly
  refine .share matrix ?_
  keep matrix
  refine .share vector ?_
  keep vector
  refine .share first ?_
  keep first
  refine .share numbers ?_
  keep numbers
  exact oracular_picking hn hγ num hq (by poly) (Poly.received hn (.un_const k) hq hd first)
    (Poly.opens hn.weaken (.un_const k) hζ.weaken matrix.weaken vector.weaken η₁ η₂ dv hd.weaken (by poly) first.weaken
      numbers.weaken)
    (.ofFn_fun (Poly.message hn.weaken hζ.weaken dv
      (Poly.mask hn.weaken (.un_const k) hζ.weaken vector.weaken (by poly)) numbers.weaken))

end

theorem reduces_keyText (num : ∀ q, 2 ≤ q → Numbers k k q √(1 : ℚ) 1 γ₀ η) :
    (keyText k η₁ γ₀ η).Reduces (findK (k + k) γ₀) := by
  intro Γ a q ζ b hn hq hζ hb
  have len := (QL.Poly.un_const (k + 1)).un_mul ((QL.Poly.un_const k).un_mul (hn.un_mul hq.un_size))
  have (p : (Γ.sub fun i => 2 ≤ q i).ι) : NeZero (q p.1) := ⟨by have := p.2; omega⟩
  exact oracular_listPick hn (by poly) (oracular_key hn.weakenSub hq.weakenSub hζ.weakenSub
    (QL.Poly.list_take_un len hb).weakenSub (num 2 le_rfl).one_lt fun p => num _ p.2)

/-- The three parts of the string that is given. -/
private theorem poly_given {Γ : Ctx} {n q : Γ.ι → ℕ} {b : Γ.ι → List Bool} (hn : PolyU Γ n) (hq : Poly Γ q)
    (hb : Poly Γ b) : Poly Γ (fun i => givenDu (q i) (b i)) ∧ Poly Γ (fun i => givenKey k (n i) (q i) (b i)) ∧
      PolyU (Γ.sub fun i => 2 ≤ q i ∧ givenDu (q i) (b i) ≤ (q i).size) (fun p => givenDu (q p.1) (b p.1)) ∧
      Poly (Γ.sub fun i => 2 ≤ q i ∧ givenDu (q i) (b i) ≤ (q i).size) fun p =>
        givenCipher k (n p.1) (q p.1) dv (b p.1) := by
  have size := hq.un_size
  have hd : Poly Γ fun i => givenDu (q i) (b i) := (QL.Poly.list_take_un size hb).nat_ofBits
  have hd' := PolyU.of_le (Γ := Γ.sub fun i => 2 ≤ q i ∧ givenDu (q i) (b i) ≤ (q i).size) hd.weakenSub size.weakenSub
    fun p => p.2.2
  exact ⟨hd, by poly [givenKey], hd', by poly [givenCipher]⟩

theorem reduces_messageText (num : ∀ q, 2 ≤ q → Numbers k k q √ωsq ωsq γ₀ η) :
    (messageText k η₁ η₂ dv ωsq γ₀ η).Reduces (findK (k + k) γ₀) := by
  intro Γ a q ζ b hn hq hζ hb
  obtain ⟨hd, he, hd', hy⟩ := poly_given (k := k) (dv := dv) hn hq hb
  have (p : (Γ.sub fun i => 2 ≤ q i ∧ givenDu (q i) (b i) ≤ (q i).size).ι) : NeZero (q p.1) := ⟨by have := p.2.1; omega⟩
  exact oracular_listPick hn (by poly) (oracular_message hn.weakenSub hq.weakenSub hζ.weakenSub he.weakenSub
    (num 2 le_rfl).one_lt (fun p => num _ p.2.1) hd' hy)

end QL.KEM

namespace QL.DSA.Poly

open MLWE KEM QL.Poly

variable {Γ : Ctx} {n q k l : Γ.ι → ℕ} {b : Γ.ι → List Bool} {η : ℕ}

derive_poly unary highLen
derive_poly power2Round [modPm] given fixed d
derive_poly fit given fixed η
derive_poly decodeHigh given unary n, unary k, unary l
derive_poly bitPack given fixed a b

@[poly] theorem red [∀ i, NeZero (q i)] {s : ∀ i, Fin (k i) → Fin (n i) → ℤ} (hq : Poly Γ q) (hs : Poly Γ s) :
    Poly Γ fun i => red (q i) (s i) :=
  hs.fun_map (φ := fun i f => (Int.cast : ℤ → ZMod (q i)) ∘ f) (var.fun_map (KEM.Poly.res hq.weaken⁺ (by poly)))

variable [∀ i, NeZero (q i)] {ζ : ∀ i, ZMod (q i)} {f : ∀ i, KEM.Arr (n i) (q i)}
  {t : ∀ i, Fin (l i) → KEM.Arr (n i) (q i)}
  {A : ∀ i, Fin (k i) → Fin (l i) → KEM.Arr (n i) (q i)} {c : ∀ i, DSA.Coins (n i) (q i) (k i) (l i) η}

theorem highSample [∀ i, NeZero (n i)] (hn : PolyU Γ n) (hk : PolyU Γ k) (hq : Poly Γ q)
    (high : Poly Γ fun i => (DSA.decodeHigh (q i) (l i) (b i) : Fin (k i) → Fin (n i) → ℕ)) :
    Poly Γ fun i => (highSample (q i) (l i) (b i) : Fin (k i) → NegacyclicMod (n i) (q i)) := by
  refine KEM.Poly.polys (.resize_small ?_ (.finPi hk.bd (.finPi hn.bd (.zmod hq))) fun _ _ _ => trivial)
  poly

variable (hn : PolyU Γ n)
include hn

private theorem evalAt {g : ∀ i, KEM.Arr (n i) (q i)} (hq : Poly Γ q) (hf : Poly Γ f) (hg : Poly Γ g) :
    Poly Γ fun i l => ∑ j, f i j * g i l ^ j.1 := by
  refine .resize_small ?_ (.finPi hn.bd (.zmod hq)) fun _ _ => trivial
  poly

/-- The roots are formed once. -/
@[poly] theorem ntt (hζ : Poly Γ ζ) (hf : Poly Γ f) : Poly Γ fun i => ntt (ζ i) (f i) :=
  have := (un_const 2).un_mul hn
  evalAt hn hζ.zmod_modulus hf (g := fun i l => KEM.gamma (2 * n i) (ζ i) l) (by poly)

private theorem interpolate {g : ∀ i, KEM.Arr (n i) (q i)} (hq : Poly Γ q) (hf : Poly Γ f) (hg : Poly Γ g) :
    Poly Γ fun i (l : Fin (n i)) => (n i : ZMod (q i))⁻¹ * ∑ j, f i j * g i j ^ l.1 := by
  refine .resize_small ?_ (.finPi hn.bd (.zmod hq)) fun _ _ => trivial
  poly

/-- So are their inverses. -/
@[poly] theorem nttInv (hζ : Poly Γ ζ) (hf : Poly Γ f) : Poly Γ fun i => nttInv (ζ i) (f i) :=
  have := (un_const 2).un_mul hn
  have hq := hζ.zmod_modulus
  interpolate hn hq hf (g := fun i j => (KEM.gamma (2 * n i) (ζ i) j)⁻¹) (by poly)

variable (hk : PolyU Γ k) (hl : PolyU Γ l) (hζ : Poly Γ ζ)
include hk hl hζ

private theorem mulTransforms (hA : Poly Γ A) (ht : Poly Γ t) :
    Poly Γ fun i r => DSA.nttInv (ζ i) (∑ j, A i r j * t i j) := by
  have hq := hζ.zmod_modulus
  refine lam (.fin hk) (nttInv hn.weaken hζ.weaken
    (.resize_small ?_ (.finPi hn.bd.weaken (.zmod hq.weaken)) fun _ _ => trivial))
  poly

/-- The transforms of the vector are formed once for all rows. -/
@[poly] theorem mulVec (hA : Poly Γ A) (ht : Poly Γ t) : Poly Γ fun i => mulVec (ζ i) (A i) (t i) := by
  exact mulTransforms hn hk hl hζ hA (t := fun i j => DSA.ntt (ζ i) (t i j)) (by poly)

omit [∀ i, NeZero (q i)] hk hζ in
theorem s₁ (hc : Poly Γ c) : Poly Γ fun i => (c i).s₁ := by
  poly [Coins.s₁]

omit [∀ i, NeZero (q i)] hl hζ in
theorem s₂ (hc : Poly Γ c) : Poly Γ fun i => (c i).s₂ := by
  poly [Coins.s₂]

theorem image (hc : Poly Γ c) : Poly Γ fun i => (c i).t (ζ i) := by
  have hq := hζ.zmod_modulus
  have h₁ := mulVec hn hk hl hζ hc.fst (red hq (s₁ hn hl hc))
  have h₂ := red hq (s₂ hn hk hc)
  refine .resize_small ?_ (.finPi hk.bd (.finPi hn.bd (.zmod hq))) fun _ _ _ => trivial
  poly [Coins.t]

@[poly] theorem pk (hc : Poly Γ c) : Poly Γ fun i => (c i).pk (ζ i) := by
  have vector := image hn hk hl hζ hc
  have high : Poly Γ fun i => (c i).t₁ (ζ i) := by poly [Coins.t₁]
  poly [Coins.pk]

@[poly] theorem sk (hc : Poly Γ c) : Poly Γ fun i => (c i).sk (ζ i) := by
  have vector := image hn hk hl hζ hc
  poly [Coins.sk, s₂, s₁, Coins.t₀]

theorem complete {s : ∀ i, Fin (l i) → Fin (n i) → ℤ}
    (matrix : Poly Γ fun i => (decodeMat 0 (b i) : Fin (k i) → Fin (l i) → KEM.Arr (n i) (q i)))
    (high : Poly Γ fun i => (DSA.decodeHigh (q i) (l i) (b i) : Fin (k i) → Fin (n i) → ℕ)) (hs : Poly Γ s) :
    Poly Γ fun i => complete (k := k i) η (ζ i) (b i) (s i) := by
  have hq := hζ.zmod_modulus
  have product := mulVec hn hk hl hζ matrix (red hq hs)
  poly [DSA.complete]

end Poly

open MLWE KEM Machine

variable {k l η₁ : ℕ} {ωsq γ₀ η : ℚ}

/-- The public key is decoded once, for the instance and for the tests of all members of the list. -/
private theorem oracular_key {Γ : Ctx} {a q : Γ.ι → ℕ} [∀ i, NeZero (q i)] {ζ : ∀ i, ZMod (q i)} {b : Γ.ι → List Bool}
    (hn : PolyU Γ fun i => 2 ^ a i) (hq : Poly Γ q) (hζ : Poly Γ ζ) (hb : Poly Γ b) (hγ : 1 < γ₀)
    (num : ∀ i, Numbers l k (q i) √ωsq ωsq γ₀ η) :
    Oracular Γ (fun i => 2 ^ a i) (fun _ => findK (l + k) γ₀) (fun i => 1 + (2 ^ a i).log2) fun i =>
      picking (n := 2 ^ a i) (d := l) (m := k) (matOf (nttInv (ζ i)) (decodeMat 0 (b i))) (highSample (q i) l (b i))
        ωsq γ₀ η (fun p => (complete (k := k) η₁ (ζ i) (b i) (KEM.rows p.1)).pk (ζ i) = b i)
        fun p => (complete (k := k) η₁ (ζ i) (b i) (KEM.rows p.1)).sk (ζ i) := by
  have matrix : Poly Γ fun i => (decodeMat 0 (b i) : Fin k → Fin l → KEM.Arr (2 ^ a i) (q i)) := by poly
  have high : Poly Γ fun i => (decodeHigh (q i) l (b i) : Fin k → Fin (2 ^ a i) → ℕ) := by poly
  have completed : Poly (Γ.all fun i => Sol (2 ^ a i) l k) fun p =>
      complete (k := k) η₁ (ζ p.1) (b p.1) (KEM.rows p.2.1.1) :=
    Poly.complete hn.weaken (.un_const k) (.un_const l) hζ.weaken matrix.weaken high.weaken (by poly)
  refine .share matrix ?_
  keep matrix
  exact oracular_picking hn hγ num hq (by poly) (Poly.highSample hn (.un_const k) hq high) (by poly) (by poly)

theorem reduces_keyText (num : ∀ q, 2 ≤ q → Numbers l k q √ωsq ωsq γ₀ η) :
    (keyText k l η₁ ωsq γ₀ η).Reduces (findK (l + k) γ₀) := by
  intro Γ a q ζ b hn hq hζ hb
  have u (c : ℕ) : PolyU Γ fun _ => c := .un_const c
  have len := ((u k).un_mul ((u l).un_mul (hn.un_mul hq.un_size))).un_add ((u k).un_mul (hn.un_mul (highLen.polyU hq)))
  have (p : (Γ.sub fun i => 2 ≤ q i).ι) : NeZero (q p.1) := ⟨by have := p.2; omega⟩
  exact oracular_listPick hn (by poly) (oracular_key hn.weakenSub hq.weakenSub hζ.weakenSub
    (QL.Poly.list_take_un len hb).weakenSub (num 2 le_rfl).one_lt fun p => num _ p.2)

end QL.DSA
