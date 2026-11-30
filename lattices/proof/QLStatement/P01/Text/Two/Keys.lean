/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Keys.MLDSA
public import QLStatement.P01.Text.Decoding.Samples

/-! TRUSTED; no machine here. The algorithms of the statements on Module-LWE, ML-KEM and ML-DSA, which stand beside the
paper or make its Section 12.5 concrete: the algorithm of Theorem C (a), then a filter on its list. -/

public section

namespace QL.MLWE

variable {D m : ℕ}

/-- `2` if `C > 2^k`, else `1`. -/
@[expose] def baseOf (C : ℚ) (k : ℕ) : ℚ := if 2 ^ k < C then 2 else 1

/-- The number `η` for a given `C > 1` and `k = D + m`. -/
@[expose] def etaOf (C : ℚ) (k : ℕ) : ℚ := min 1 (C / baseOf C k ^ k - 1) / (3 * k)

/-- The number `γ₀` for a given `C > 1` and `k = D + m`. -/
@[expose] def gammaOf (C : ℚ) (k : ℕ) : ℚ := baseOf C k * (1 + etaOf C k)

/-- The members of a list with `q^m > C ‖(s, e)‖^(D + m)`. -/
@[expose] noncomputable def keep {n : ℕ} [NeZero n] (C : ℚ) (q : ℤ) (l : List (Sol n D m)) : List (Pair D m n) :=
  (l.map rowsOf).filter fun p => C ^ 2 * (keyNormSq p.1 p.2 : ℚ) ^ (D + m) < (q : ℚ) ^ (2 * m)

/-- The first key, if there is one. -/
@[expose] def writeKey {n : ℕ} (κ : ℕ) (l : List (Pair D m n)) : List Bool := l.casesOn [] fun p _ => keyBits κ p

/-- All keys, if there are at most `ℓ`. -/
@[expose] def writeList {n : ℕ} (κ ℓ : ℕ) (l : List (Pair D m n)) : List Bool :=
  if l.length ≤ ℓ then listBits κ l else []

variable [radiusTask.Method]

/-- The algorithm of Theorem C (a), then `write` of its list; a sublattice is dropped. -/
@[expose] noncomputable def listThen {n q d : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q))
    (u : Fin m → NegacyclicMod n q) (ωsq γ₀ η : ℚ) (write : List (Sol n d m) → List Bool) : Alg filtSig (List Bool) :=
  (listDecode A u ωsq γ₀ η).bind fun y => .pure (y.casesOn write fun _ => [])

/-- The program on the bits of its input, for `ω = 1` and the numbers `γ₀`, `η` that belong to `C`; `write` gives the
bits of the output, none for «failed». -/
@[expose] noncomputable def keysText (C : ℚ) (a κ : ℕ) (write : List (Pair D m (2 ^ a)) → List Bool) :
    List Bool → Alg filtSig (List Bool) :=
  onInstance a κ D m fun q A u => listThen A u 1 (gammaOf C (D + m)) (etaOf C (D + m)) fun l => write (keep C q l)

variable (D m) in
/-- The program of the statement. -/
@[expose] noncomputable def keyText (C a κ : ℕ) : List Bool → Alg filtSig (List Bool) :=
  keysText (D := D) (m := m) C a κ (writeKey κ)

variable (D m) in
/-- The program of the statement with lists of at most `ℓ` keys. -/
@[expose] noncomputable def listText (C : ℚ) (ℓ a κ : ℕ) : List Bool → Alg filtSig (List Bool) :=
  keysText (D := D) (m := m) C a κ (writeList κ ℓ)

end QL.MLWE

namespace QL.KEM

open MLWE

section
variable {n q k l d m : ℕ}

/-- All coefficients are at most `B` in absolute value. -/
@[expose] def CoefLe {n k : ℕ} (B : ℕ) (s : Fin k → Fin n → ℤ) : Prop := ∀ i j, |s i j| ≤ B

/-- The `k n` numbers of `d` bits with which a string begins. -/
@[expose] def firstPart (d : ℕ) (c : List Bool) : Fin k → Fin n → ℕ := fun i => byteDecode d (c.drop (i * (n * d)))

/-- The matrix whose rows follow `o` vectors. -/
@[expose] def decodeMat (o : ℕ) (b : List Bool) : Fin k → Fin l → Arr n q :=
  fun i => decodeVec (b.drop ((i + o) * (l * (n * q.size))))

/-- The encryption key for `Â`, `s`, `e`. -/
@[expose] def ekOf [NeZero n] (ζ : ZMod q) (A : Fin k → Fin k → Arr n q) (s e : Fin k → Fin n → ℤ) : List Bool :=
  encodeVec (mulVecNTT ζ A (nttVec ζ s) + nttVec ζ e) ++ (List.ofFn A).flatMap encodeVec

/-- The number in the `i`-th block of `κ` words. -/
@[expose] def numAt (κ i : ℕ) (x : List Bool) : ℕ := natOfBits ((x.drop (64 * κ * i)).take (64 * κ))

open Classical in
/-- The first member of the list that passes the test. -/
@[expose]
noncomputable def pick (test : Sol n d m → Prop) (l : List (Sol n d m)) : Option (Sol n d m) := l.find? fun p => test p

variable [NeZero n]

/-- The coefficients of a vector over `R`. -/
@[expose] noncomputable def rows (s : Fin k → Negacyclic ℤ n) : Fin k → Fin n → ℤ := fun i => (s i).coefficients

/-- The vector over `R` or `R_q` with the given coefficients. -/
@[expose]
noncomputable def polys {S : Type} [CommRing S] (t : Fin k → Fin n → S) : Fin k → Negacyclic S n :=
  fun i => ofCoefficients (t i)

/-- The matrix over `R_q` whose entries have the given transforms. -/
@[expose]
noncomputable def matOf (inv : Arr n q → Arr n q) (A : Fin k → Fin l → Arr n q) :
    Matrix (Fin k) (Fin l) (NegacyclicMod n q) :=
  .of fun i => polys (inv ∘ A i)

/-- `(s, e)` is small and gives the key `ek`. -/
@[expose] def Explains (η₁ : ℕ) (ζ : ZMod q) (ek : List Bool) (s e : Fin k → Fin n → ℤ) : Prop :=
  CoefLe η₁ s ∧ CoefLe η₁ e ∧ ekOf ζ (decodeMat 1 ek) s e = ek

/-- `c` is the compression of `x + z` for some `|z| ≤ B`. -/
@[expose] def Near (d B : ℕ) (x : ZMod q) (c : ℕ) : Prop :=
  ∃ z ∈ List.range (2 * B + 1), compress d (x + Nat.cast z - Nat.cast B) = c

/-- `Aᵀ y`. -/
@[expose] def maskVec (ζ : ZMod q) (ek : List Bool) (y : Fin k → Fin n → ℤ) : Fin k → Arr n q :=
  fun i => nttInv ζ (mulVecNTT ζ (fun i j => decodeMat 1 ek j i) (nttVec ζ y) i)

/-- `tᵀ y`. -/
@[expose] def mask (ζ : ZMod q) (ek : List Bool) (y : Fin k → Fin n → ℤ) : Arr n q :=
  nttInv ζ (∑ i, multiplyNTTs ζ (decodeVec ek i) (nttVec ζ y i))

/-- The message, from the second part `c₂` of the ciphertext, `t` and `y`. -/
@[expose] def message (dv : ℕ) (ζ : ZMod q) (ek c₂ : List Bool) (y : Fin k → Fin n → ℤ) : Fin n → Bool :=
  fun j => compress 1 (decompress q dv (byteDecode dv c₂ j) - mask ζ ek y j) = 1

/-- `c` begins with an encryption under `y`. -/
@[expose] def Opens (η₁ η₂ du dv : ℕ) (ζ : ZMod q) (ek c : List Bool) (y : Fin k → Fin n → ℤ) : Prop :=
  CoefLe η₁ y ∧
  (∀ i j, Near du η₂ (maskVec ζ ek y i j) (firstPart du c i j)) ∧
  ∀ j, Near dv η₂ (mask ζ ek y j + decompress q 1 (message dv ζ ek (c.drop (k * (n * du))) y j).toNat)
    (byteDecode dv (c.drop (k * (n * du))) j)

/-- The vector `u` that a ciphertext determines. -/
@[expose] noncomputable def received (q du : ℕ) (c : List Bool) : Fin k → NegacyclicMod n q :=
  polys fun i j => decompress q du (firstPart du c i j)

/-- The number `d_u` in a string that begins with `given q d_u ek c`. -/
@[expose] def givenDu (q : ℕ) (b : List Bool) : ℕ := natOfBits (b.take q.size)

/-- The key in a string that begins with `given q d_u ek c`. -/
@[expose] def givenKey (k n q : ℕ) (b : List Bool) : List Bool := (b.drop q.size).take ((k + 1) * (k * (n * q.size)))

/-- The ciphertext in a string that begins with `given q d_u ek c`. -/
@[expose] def givenCipher (k n q dv : ℕ) (b : List Bool) : List Bool :=
  (b.drop (q.size + (k + 1) * (k * (n * q.size)))).take (k * (n * givenDu q b) + n * dv)

variable [radiusTask.Method]

/-- If `T` holds: the algorithm of Theorem C (a) on `(A, u)`; the output for the member picked, then a one; nothing if
there is none. The lines `[12, 5, ·]` are the instance, the member and the output in Section 12.5. -/
@[expose] noncomputable def listPick (T : Prop) [Decidable T] (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q))
    (u : Fin m → NegacyclicMod n q) (ωsq γ₀ η : ℚ) (test : Sol n d m → Prop) (out : Sol n d m → List Bool) :
    Alg filtSig (List Bool) :=
  if T then do
    let x ← Alg.step [12, 5, 1] (A, u)
    let y ← listDecode x.1 x.2 ωsq γ₀ η
    let p ← Alg.step [12, 5, 2] (y.elim (pick test) fun _ => none)
    Alg.step [12, 5, 3] (p.casesOn [] fun p => out p ++ [true])
  else .pure []

variable (n k) in
/-- Find `dk` from `ek`. -/
@[expose] noncomputable def solveKey (η₁ : ℕ) (γ₀ η : ℚ) (ζ : ZMod q) (ek : List Bool) : Alg filtSig (List Bool) :=
  listPick (n := n) (d := k) (m := k) (2 ≤ q) (matOf (nttInv ζ) (decodeMat 1 ek)) (polys (nttInv ζ ∘ decodeVec ek)) 1
    γ₀ η (fun p => Explains η₁ ζ ek (rows p.1) (rows p.2)) fun p => encodeVec (nttVec ζ (rows p.1))

end

/-- An algorithm that is given `a = lg n`, `q`, `ζ` and a string. -/
abbrev Text : Type 1 := ∀ (_ q : ℕ), ZMod q → List Bool → Alg filtSig (List Bool)

/-- The text on the bits `x` of the input: `q` and `ζ` in `κ` words each, then the string. -/
@[expose] def Text.onInput (t : Text) (a κ : ℕ) (x : List Bool) : Alg filtSig (List Bool) :=
  t a (numAt κ 0 x) (numAt κ 1 x) (x.drop (128 * κ))

variable [radiusTask.Method]

/-- Key recovery. -/
@[expose] noncomputable def keyText (k η₁ : ℕ) (γ₀ η : ℚ) : Text := fun a q ζ b =>
  solveKey (2 ^ a) k η₁ γ₀ η ζ (b.take ((k + 1) * (k * (2 ^ a * q.size))))

/-- Message recovery. -/
@[expose] noncomputable def messageText (k η₁ η₂ dv : ℕ) (ωsq γ₀ η : ℚ) : Text := fun a q ζ b =>
  let du := givenDu q b
  let ek := givenKey k (2 ^ a) q b
  let c := givenCipher k (2 ^ a) q dv b
  listPick (n := 2 ^ a) (d := k) (m := k) (2 ≤ q ∧ du ≤ q.size) (matOf (nttInv ζ) fun i j => decodeMat 1 ek j i)
    (received q du c) ωsq γ₀ η (fun p => Opens η₁ η₂ du dv ζ ek c (rows p.1))
    fun p => List.ofFn (message dv ζ ek (c.drop (k * (2 ^ a * du))) (rows p.1))

end QL.KEM

namespace QL.DSA

open MLWE KEM

variable {n q k l : ℕ}

/-- The vector `t₁` of a public key. -/
@[expose] def decodeHigh (q l : ℕ) (pk : List Bool) : Fin k → Fin n → ℕ :=
  firstPart (highLen q) (pk.drop (k * (l * (n * q.size))))

/-- The first `b` such that `x + η - b` has the high part `h`. -/
@[expose] def fit (η : ℕ) (x : ZMod q) (h : ℕ) : Fin (2 * η + 1) :=
  ((List.finRange (2 * η + 1)).find? fun b => (power2Round 13 (x + Nat.cast η - Nat.cast b.1)).1 = h).getD 0

/-- The key with the matrix of `pk`, the vector `s`, and an `s₂` that is fitted to the `t₁` of `pk`. -/
@[expose] def complete (η : ℕ) (ζ : ZMod q) (pk : List Bool) (s : Fin l → Fin n → ℤ) : DSA.Coins n q k l η :=
  (decodeMat 0 pk, fun i j => .ofNat _ (η - s i j).toNat,
    fun i j => fit η (mulVec ζ (decodeMat 0 pk) (red q s) i j) (decodeHigh q l pk i j))

/-- The vector `2^13 t₁` of a public key. -/
@[expose] noncomputable def highSample {n k : ℕ} [NeZero n] (q l : ℕ) (pk : List Bool) : Fin k → NegacyclicMod n q :=
  polys fun i j => (2 ^ 13 * decodeHigh q l pk i j : ℕ)

/-- Recovery of a signing key: keep a member `s₁` of the list that can be completed to a key with the public key
`pk`. -/
@[expose] noncomputable def keyText [radiusTask.Method] (k l η₁ : ℕ) (ωsq γ₀ η : ℚ) : Text := fun a q ζ b =>
  let pk := b.take (k * (l * (2 ^ a * q.size)) + k * (2 ^ a * highLen q))
  listPick (n := 2 ^ a) (d := l) (m := k) (2 ≤ q) (matOf (nttInv ζ) (decodeMat 0 pk)) (highSample q l pk) ωsq γ₀ η
    (fun p => (complete (k := k) η₁ ζ pk (KEM.rows p.1)).pk ζ = pk)
    fun p => (complete (k := k) η₁ ζ pk (KEM.rows p.1)).sk ζ

end QL.DSA
