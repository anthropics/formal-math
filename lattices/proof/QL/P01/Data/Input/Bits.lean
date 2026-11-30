/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.AppendixC.Bits
public import QL.P01.Data.Input.Basic
public import QL.Data.Algebra.RealSubfield
import QL.Poly.Tactic.Enc.Derive
import QL.Data.Matrix.Basic

/-! # The bit length of Definition C.2, and its comparison with the size of the tree encoding -/

public section

namespace QL

attribute [fields] instEncLatDataEN

open NumberField Module Matrix

section Instances
variable {α β ι κ : Type}

theorem bits_rat (q : ℚ) : bits q = max 1 q.num.natAbs.size + q.den.size := rfl
theorem bits_int (z : ℤ) : bits z = max 1 z.natAbs.size + 1 := by
  change bits (z : ℚ) = _
  rw [bits_rat, Rat.num_intCast, Rat.den_intCast]
  rfl
theorem bits_nat (n : ℕ) : bits n = max 1 n.size + 1 := by
  change bits (n : ℚ) = _
  rw [bits_rat, Rat.num_natCast, Rat.den_natCast]
  rfl
theorem bits_mk [HasBits α] [HasBits β] (a : α) (b : β) : bits (a, b) = bits a + bits b := rfl
theorem bits_list [HasBits α] (l : List α) : bits l = (l.map bits).sum := rfl
theorem bits_fun {β : ι → Type} [Fintype ι] [∀ i, HasBits (β i)] (f : ∀ i, β i) : bits f = ∑ i, bits (f i) := rfl
theorem bits_matrix [Fintype ι] [Fintype κ] [HasBits α] (A : Matrix ι κ α) : bits A = ∑ i, ∑ j, bits (A i j) := rfl
theorem bits_en {k : ℕ} (x : EN k) : bits x = ∑ j, bits (coord x j) := rfl
theorem bits_ideal {k : ℕ} (𝔞 : FractionalIdealOf (EN k)) : bits 𝔞 = bits (idealDen 𝔞) + bits (idealHNF 𝔞) := rfl
theorem bits_latData {k : ℕ} [Fintype ι] (U : LatData (EN k) ι) : bits U = bits U.ideal + bits U.T := rfl

theorem bits_apply_le {β : ι → Type} [Fintype ι] [∀ i, HasBits (β i)] (f : ∀ i, β i) (i : ι) : bits (f i) ≤ bits f :=
  Finset.single_le_sum (f := fun i => bits (f i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem bits_entry_le [Fintype ι] [Fintype κ] [HasBits α] (A : Matrix ι κ α) (i j) : bits (A i j) ≤ bits A :=
  (bits_apply_le (A i) j).trans (bits_apply_le (β := fun _ => κ → α) A i)

theorem card_mul_le_bits {β : ι → Type} [Fintype ι] [∀ i, HasBits (β i)] {f : ∀ i, β i} {c : ℕ}
    (h : ∀ i, c ≤ bits (f i)) :
    Fintype.card ι * c ≤ bits f := Finset.card_nsmul_le_sum _ _ _ fun i _ => h i

theorem two_le_bits_rat (q : ℚ) : 2 ≤ bits q := by
  have := Nat.size_pos.2 q.pos
  rw [bits_rat]
  omega

/-- `N` is at most the bit length of an element of `E_N`. -/
theorem two_pow_le_bits {k : ℕ} (x : EN k) : 2 ^ k * 2 ≤ bits x :=
  (congrArg (· * 2) (Fintype.card_fin _)).ge.trans (card_mul_le_bits (f := coord x) fun _ => two_le_bits_rat _)

/-- The length of a vector over `E_N`, times `N`, is at most its bit length. -/
theorem card_mul_two_pow_le_bits {k : ℕ} [Fintype ι] (x : ι → EN k) : Fintype.card ι * (2 ^ k * 2) ≤ bits x :=
  card_mul_le_bits fun _ => two_pow_le_bits _

theorem card_mul_card_le_bits {k : ℕ} [Fintype ι] [Fintype κ] (A : Matrix ι κ (EN k)) :
    Fintype.card ι * (Fintype.card κ * (2 ^ k * 2)) ≤ bits A :=
  card_mul_le_bits (β := fun _ => κ → EN k) fun i => card_mul_two_pow_le_bits (A i)

theorem abs_lt_two_pow_bits (q : ℚ) : |q| < 2 ^ (bits q - 1) := by
  have := Nat.size_pos.2 q.pos
  rw [Rat.abs_eq_natAbs_div]
  refine (div_le_self (by positivity) (by exact_mod_cast q.pos)).trans_lt ?_
  exact_mod_cast Nat.size_le.1 (by rw [bits_rat]; omega)

/-- (C.1), third inequality: `|x| ≤ 2 N 2 ^ bits x`, for an element. -/
theorem abs_place_le_bits {k : ℕ} (x : EN k) (v : Place (EN k)) : |v x| ≤ 2 * 2 ^ k * 2 ^ bits x := by
  refine (abs_le_of_coord (c := 2 ^ bits x) (fun j => ?_) v).trans (by gcongr; linarith)
  exact_mod_cast (abs_lt_two_pow_bits _).le.trans (pow_le_pow_right₀ one_le_two
    ((Nat.sub_le ..).trans (bits_apply_le (coord x) j)))

/-- (C.1), third inequality, for a vector. -/
theorem placeLe_bits {k : ℕ} [Fintype ι] (x : ι → EN k) : PlaceLe x (2 * 2 ^ k * 2 ^ bits x) := fun v i =>
  (abs_place_le_bits _ v).trans (by gcongr; exacts [one_le_two, bits_apply_le x i])

/-- (C.1), third inequality, for a matrix. -/
theorem placeLe_uncurry_bits {k : ℕ} [Fintype ι] [Fintype κ] (A : Matrix ι κ (EN k)) :
    PlaceLe (Function.uncurry A) (2 * 2 ^ k * 2 ^ bits A) := fun v p =>
  (abs_place_le_bits _ v).trans (by gcongr; exacts [one_le_two, bits_entry_le A p.1 p.2])

/-- A rational number with denominator at most `2^a` and absolute value at most `2^b`. -/
theorem bits_rat_le {q : ℚ} {a b : ℕ} (ha : q.den ≤ 2 ^ a) (hb : |q| ≤ 2 ^ b) : bits q ≤ 2 * a + b + 2 := by
  have num : q.num.natAbs ≤ 2 ^ (b + a) := by
    rw [Rat.abs_eq_natAbs_div, div_le_iff₀ (mod_cast q.pos)] at hb
    exact le_trans (mod_cast hb) ((Nat.mul_le_mul_left (2 ^ b) ha).trans_eq (pow_add ..).symm)
  have := Nat.size_le_succ num
  have := Nat.size_le_succ ha
  rw [bits_rat]
  omega

theorem bits_int_le {z : ℤ} {b : ℕ} (h : |z| ≤ 2 ^ b) : bits z ≤ b + 2 :=
  (bits_rat_le (q := z) (a := 0) (by simp) (mod_cast h)).trans_eq (by simp)

theorem bits_fun_le {β : ι → Type} [Fintype ι] [∀ i, HasBits (β i)] {f : ∀ i, β i} {c : ℕ} (h : ∀ i, bits (f i) ≤ c) :
    bits f ≤ Fintype.card ι * c := Finset.sum_le_card_nsmul _ _ _ fun i _ => h i

end Instances

/-! ### The bit length and the size of the encoding -/

/-- The bit length is at most twice the size of the encoding. -/
class BitsLe (α : Type) [Enc α] [HasBits α] : Prop where
  le (x : α) : bits x ≤ 2 * leafCount x

/-- The size of the encoding is at most quadratic in the bit length. -/
class BitsGe {I : Type} (α : I → Type) [∀ i, Enc (α i)] [∀ i, HasBits (α i)] : Prop where
  le : ∃ᵈ c : ℕ, ∀ i (x : α i), leafCount x ≤ c * (bits x + 1) ^ 2

/-- Every object has at least one bit. -/
class BitsPos (α : Type) [HasBits α] : Prop where
  pos (x : α) : 0 < bits x

/-- The list of the indices, which the encoding of a function contains, has at most quadratic size. -/
class Labels {I : Type} (ι : I → Type) [∀ i, Fintype (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] : Prop where
  le : ∃ᵈ c : ℕ, ∀ i, leafCount (Enumeration.list : List (ι i)) ≤ c * (Fintype.card (ι i) + 1) ^ 2

section Comparison
variable {α β ι κ : Type} [Enc α] [HasBits α] [Enc β] [HasBits β] [Fintype ι] [Enumeration ι] [Enc ι] [Fintype κ]
  [Enumeration κ] [Enc κ] {δ : ι → Type} [∀ j, Enc (δ j)] [∀ j, HasBits (δ j)] {k : ℕ}

omit [∀ j, HasBits (δ j)] in
private theorem leafCount_fun_eq (f : ∀ j, δ j) :
    leafCount f = leafCount (Enumeration.list : List ι) + ∑ j, leafCount (f j) := by
  classical rw [leafCount_fun, ← List.sum_toFinset _ Enumeration.nodup, Enumeration.toFinset_list]

instance : BitsLe ℚ := ⟨fun q => by have := size_add_size_le q; rw [bits_rat]; omega⟩
instance : BitsLe ℤ := ⟨fun z => by have := size_natAbs_add_two_le z; rw [bits_int]; omega⟩
instance : BitsLe ℕ := ⟨fun n => by have := size_lt_leafCount n; rw [bits_nat]; omega⟩

instance [BitsLe α] [BitsLe β] : BitsLe (α × β) :=
  ⟨fun p => (add_le_add (BitsLe.le p.1) (BitsLe.le p.2)).trans_eq (mul_add ..).symm⟩

instance [BitsLe α] : BitsLe (List α) := ⟨fun l => by
  have := List.sum_le_sum (l := l) fun x _ => BitsLe.le x
  rw [List.sum_map_mul_left] at this
  rw [bits_list, leafCount_list]
  omega⟩

instance [∀ j, BitsLe (δ j)] : BitsLe (∀ j, δ j) := ⟨fun f => by
  have := Finset.sum_le_sum (s := .univ) fun j _ => BitsLe.le (f j)
  rw [← Finset.mul_sum] at this
  rw [bits_fun, leafCount_fun_eq]
  omega⟩

instance [BitsLe α] : BitsLe (Matrix ι κ α) := inferInstanceAs (BitsLe (ι → κ → α))
instance : BitsLe (EN k) := ⟨fun x => BitsLe.le (coord x)⟩
instance : BitsLe (FractionalIdealOf (EN k)) := ⟨fun 𝔞 => BitsLe.le (idealDen 𝔞, idealHNF 𝔞)⟩
instance : BitsLe (LatData (EN k) ι) := ⟨fun U => BitsLe.le (U.ideal, U.T)⟩

instance : BitsPos ℚ := ⟨fun q => two_pos.trans_le (two_le_bits_rat q)⟩
instance : BitsPos ℤ := ⟨fun z => BitsPos.pos (z : ℚ)⟩
instance : BitsPos ℕ := ⟨fun n => BitsPos.pos (n : ℚ)⟩
instance [BitsPos α] : BitsPos (α × β) := ⟨fun p => Nat.add_pos_left (BitsPos.pos p.1) _⟩
instance [BitsPos β] : BitsPos (α × β) := ⟨fun p => Nat.add_pos_right _ (BitsPos.pos p.2)⟩
instance [Nonempty ι] [∀ j, BitsPos (δ j)] : BitsPos (∀ j, δ j) :=
  ⟨fun f => (BitsPos.pos (f (Classical.arbitrary ι))).trans_le (bits_apply_le f _)⟩
instance [Nonempty ι] [Nonempty κ] [BitsPos α] : BitsPos (Matrix ι κ α) := inferInstanceAs (BitsPos (ι → κ → α))
instance : BitsPos (EN k) := ⟨fun x => BitsPos.pos (coord x)⟩
instance : BitsPos (FractionalIdealOf (EN k)) := ⟨fun 𝔞 => BitsPos.pos (idealDen 𝔞, idealHNF 𝔞)⟩

/-- The position in the list of the elements, as the encoding of an index. -/
@[expose, reducible] noncomputable def Enc.pos (ι : Type) [Enumeration ι] : Enc ι :=
  ⟨fun i => enc ((Enumeration.equiv ι).symm i)⟩

theorem Enc.inj_pos (ι : Type) [Enumeration ι] : @Enc.Injective ι (.pos ι) :=
  @Enc.Injective.mk ι (.pos ι) fun _ _ h => (Enumeration.equiv ι).symm.injective (Enc.Injective.inj h)

end Comparison

section Families
variable {I : Type} {α β ι κ : I → Type} [∀ i, Enc (α i)] [∀ i, HasBits (α i)] [∀ i, Enc (β i)] [∀ i, HasBits (β i)]
  [∀ i, Fintype (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Fintype (κ i)] [∀ i, Enumeration (κ i)]
  [∀ i, Enc (κ i)] {δ : ∀ i, ι i → Type} [∀ i j, Enc (δ i j)] [∀ i j, HasBits (δ i j)] {k : I → ℕ}

instance {n : I → ℕ} : Labels fun i => Fin (n i) :=
  ⟨3, fun i => (leafCount_finRange_le (n i)).trans (by rw [Fintype.card_fin]; nlinarith)⟩

instance (priority := low) Labels.comap {J : Type} (π : J → I) [h : Labels ι] : Labels fun j => ι (π j) :=
  ⟨h.le.imp fun _ h j => h (π j)⟩

theorem Labels.pos (ι : I → Type) [∀ i, Fintype (ι i)] [∀ i, Enumeration (ι i)] :
    @Labels I ι _ _ fun i => .pos (ι i) := by
  let (i : I) := Enc.pos (ι i)
  refine ⟨3, fun i => ?_⟩
  have e : leafCount (Enumeration.list : List (ι i)) = leafCount (List.finRange (Enumeration.card (ι i))) := by
    rw [leafCount_list, leafCount_list, ← List.map_get_finRange (Enumeration.list : List (ι i)), List.map_map]
    exact congrArg (List.sum · + 1) (List.map_congr_left fun j _ =>
      congrArg leafCount ((Enumeration.equiv (ι i)).symm_apply_apply j))
  exact e.trans_le ((leafCount_finRange_le _).trans (by rw [Enumeration.card_eq]; nlinarith))

instance [h : Labels ι] [h' : Labels κ] : Labels fun i => ι i × κ i := by
  obtain ⟨a, ha⟩ := h.le
  obtain ⟨b, hb⟩ := h'.le
  refine ⟨4 * (a + b) + 1, fun i => ?_⟩
  have card (σ : Type) [Fintype σ] [Enumeration σ] : (Enumeration.list : List σ).length = Fintype.card σ :=
    Enumeration.card_eq σ
  obtain h | h := isEmpty_or_nonempty (ι i × κ i)
  · rw [List.eq_nil_of_length_eq_zero ((card _).trans Fintype.card_eq_zero)]
    exact Nat.mul_pos (Nat.succ_pos _) (by positivity)
  obtain ⟨hι, hκ⟩ := nonempty_prod.1 h
  have key {c m n : ℕ} (hm : 0 < m) : n * (c * (m + 1) ^ 2) ≤ 4 * c * (m * n) ^ 2 :=
    calc _ ≤ n ^ 2 * (c * (2 * m) ^ 2) := by gcongr; exacts [Nat.le_self_pow two_ne_zero _, by omega]
      _ = _ := by ring
  set m := Fintype.card (ι i)
  set n := Fintype.card (κ i)
  calc _ ≤ _ := leafCount_product_le (Enumeration.list : List (ι i)) (Enumeration.list : List (κ i))
    _ ≤ n * (a * (m + 1) ^ 2) + m * (b * (n + 1) ^ 2) + 1 := by
      rw [card, card]
      gcongr
      exacts [ha i, hb i]
    _ ≤ 4 * a * (m * n) ^ 2 + 4 * b * (n * m) ^ 2 + 1 :=
      Nat.succ_le_succ (add_le_add (key Fintype.card_pos) (key Fintype.card_pos))
    _ = 4 * (a + b) * Fintype.card (ι i × κ i) ^ 2 + 1 * 1 ^ 2 := by rw [Fintype.card_prod]; ring
    _ ≤ _ := by rw [add_mul _ 1]; gcongr <;> omega

private theorem BitsGe.of_linear {α : Type} [Enc α] [HasBits α] (c : ℕ) (h : ∀ x : α, leafCount x ≤ c * (bits x + 1)) :
    BitsGe fun _ : I => α :=
  ⟨c, fun _ x => (h x).trans (Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero _))⟩

instance : BitsGe fun _ : I => ℚ := .of_linear 4 fun q => by
  have := leafCount_rat_le_size q
  rw [bits_rat]
  omega
instance : BitsGe fun _ : I => ℤ := .of_linear 2 fun z => by
  have := leafCount_int_le_size z
  rw [bits_int]
  omega
instance : BitsGe fun _ : I => ℕ := .of_linear 2 fun n => by
  have := leafCount_nat_le n
  rw [bits_nat]
  omega

instance (priority := low) BitsGe.comap {J : Type} (π : J → I) [h : BitsGe α] : BitsGe fun j => α (π j) :=
  ⟨h.le.imp fun _ h j => h (π j)⟩

/-- Objects that are encoded and counted as objects `f i x` of other types. -/
theorem BitsGe.of_map {γ : ∀ i, α i → Type} [∀ i x, Enc (γ i x)] [∀ i x, HasBits (γ i x)]
    [h : BitsGe fun p : Σ i, α i => γ p.1 p.2] (f : ∀ i x, γ i x) (e : ∀ i x, leafCount x = leafCount (f i x))
    (e' : ∀ i x, bits x = bits (f i x)) : BitsGe α :=
  ⟨h.le.imp fun _ h i x => e i x ▸ e' i x ▸ h ⟨i, x⟩ (f i x)⟩

instance [h : BitsGe α] [h' : BitsGe β] : BitsGe fun i => α i × β i := by
  obtain ⟨a, ha⟩ := h.le
  obtain ⟨b, hb⟩ := h'.le
  refine ⟨a + b, fun i p => (add_le_add (ha i p.1) (hb i p.2)).trans ?_⟩
  rw [add_mul, show bits p = bits p.1 + bits p.2 from rfl]
  gcongr <;> omega

private theorem sum_mul_succ_sq_le {σ : Type} [Fintype σ] {f : σ → ℕ} (pos : ∀ j, 0 < f j) (a : ℕ) :
    ∑ j, a * (f j + 1) ^ 2 ≤ 4 * a * (∑ j, f j + 1) ^ 2 :=
  calc _ ≤ ∑ j, 4 * a * f j ^ 2 := Finset.sum_le_sum fun j _ => by
        rw [mul_comm 4, mul_assoc]; exact Nat.mul_le_mul_left _ (by have := pos j; nlinarith)
    _ ≤ 4 * a * (∑ j, f j) ^ 2 := by
        rw [← Finset.mul_sum]
        exact Nat.mul_le_mul_left _ (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => Nat.zero_le _)
    _ ≤ _ := by gcongr; exact Nat.le_succ _

instance [h : BitsGe α] [∀ i, BitsPos (α i)] : BitsGe fun i => List (α i) := by
  obtain ⟨a, ha⟩ := h.le
  refine ⟨4 * a + 1, fun i l => ?_⟩
  rw [bits_list, leafCount_list, ← Fin.sum_univ_fun_getElem, ← Fin.sum_univ_fun_getElem, add_mul]
  exact add_le_add ((Finset.sum_le_sum fun j _ => ha i _).trans (sum_mul_succ_sq_le (fun _ => BitsPos.pos _) a))
    (by simp [Nat.one_le_iff_ne_zero])

instance BitsGe.pi [h : Labels ι] [h' : BitsGe fun p : Σ i, ι i => δ p.1 p.2] [∀ i j, BitsPos (δ i j)] :
    BitsGe fun i => ∀ j, δ i j := by
  obtain ⟨c, hc⟩ := h.le
  obtain ⟨a, ha⟩ := h'.le
  refine ⟨c + 4 * a, fun i f => ?_⟩
  have card : Fintype.card (ι i) * 1 ≤ bits f := card_mul_le_bits fun j => BitsPos.pos (f j)
  rw [leafCount_fun_eq, add_mul]
  exact add_le_add ((hc i).trans (by gcongr; omega))
    ((Finset.sum_le_sum fun j _ => ha ⟨i, j⟩ _).trans (sum_mul_succ_sq_le (fun _ => BitsPos.pos _) a))

instance [Labels ι] [Labels κ] [∀ i, Nonempty (κ i)] [BitsGe α] [∀ i, BitsPos (α i)] :
    BitsGe fun i => Matrix (ι i) (κ i) (α i) := inferInstanceAs (BitsGe fun i => ι i → κ i → α i)

/-- A square matrix has no empty row. -/
instance [Labels ι] [BitsGe α] [∀ i, BitsPos (α i)] : BitsGe fun i => Matrix (ι i) (ι i) (α i) :=
  @BitsGe.pi I ι _ _ _ (fun i _ => ι i → α i) _ _ _ _ fun _ j => have : Nonempty _ := ⟨j⟩; inferInstance

instance : BitsGe fun i => EN (k i) := .of_map (fun _ => coord) (fun _ _ => rfl) fun _ _ => rfl
instance : BitsGe fun i => FractionalIdealOf (EN (k i)) :=
  .of_map (fun _ 𝔞 => (idealDen 𝔞, idealHNF 𝔞)) (fun _ _ => rfl) fun _ _ => rfl
instance [Labels ι] : BitsGe fun i => LatData (EN (k i)) (ι i) :=
  .of_map (fun _ U => (U.ideal, U.T)) (fun _ _ => rfl) fun _ _ => rfl
instance [∀ i, DecidableEq (ι i)] [Labels ι] [Labels κ] [∀ i, Nonempty (κ i)] :
    BitsGe fun i => (ι i → EN (k i)) →ₗ[EN (k i)] Matrix (κ i) (κ i) (EN (k i)) :=
  .of_map (fun _ f j => f (Pi.single j 1)) (fun _ _ => rfl) fun _ _ => rfl

end Families

variable {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, HasBits (α i)] {x : ∀ i, α i} {m : Γ.ι → ℕ}

/-- Objects of polynomial size have polynomially many bits. -/
theorem Small.exists_bits_le [∀ i, BitsLe (α i)] {P : ∀ i, α i → Prop} (h : Small Γ α P) :
    ∃ m, PBd Γ m ∧ ∀ i x, P i x → bits x ≤ m i :=
  have ⟨_, hm, h⟩ := h
  ⟨_, (PBd.const 2).mul hm, fun i x hx => (BitsLe.le x).trans (Nat.mul_le_mul_left _ (h i x hx))⟩

/-- The same for the bit length. -/
theorem Small.exists_bitLength_le [∀ i, BitsLe (α i)] {P : ∀ i, α i → Prop} (h : Small Γ α P) :
    ∃ m, PBd Γ m ∧ ∀ i x, P i x → bitLength x ≤ m i :=
  have ⟨_, hm, h⟩ := h.exists_bits_le
  ⟨_, (PBd.const 1).max hm, fun i x hx => max_le_max_left 1 (h i x hx)⟩

theorem bitLength_eq {α : Type} [HasBits α] {x : α} (h : 2 ≤ bits x) : bitLength x = bits x :=
  max_eq_right (one_le_two.trans h)

@[poly] theorem Poly.bits_bd [∀ i, BitsLe (α i)] (h : Poly Γ x) : PBd Γ fun i => bits (x i) :=
  ((PBd.const 2).mul h.leafCount).of_le fun _ => BitsLe.le _

/-- Objects with polynomially many bits have polynomial size. -/
theorem Small.of_bits [h : BitsGe α] (hm : PBd Γ m) : Small Γ α fun i x => HasBits.bits x ≤ m i :=
  have ⟨c, hc⟩ := h.le
  .of_le ((PBd.const c).mul ((hm.add (.const 1)).pow 2)) fun i x hx => (hc i x).trans (by gcongr)

theorem PBd.leafCount_of_bits [BitsGe α] (h : PBd Γ fun i => bits (x i)) : PBd Γ fun i => leafCount (x i) :=
  have ⟨_, hm, le⟩ := Small.of_bits (α := α) h
  hm.of_le fun i => le i _ le_rfl

end QL
