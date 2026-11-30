/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Prepare.Klein
public import QL.Data.Arith.Digits
import QL.Quantum.Uniform.Staged.Hadamard
import QL.Algo.Lattice.Rat.Plane

/-! # Gaussian states: the circuit is uniform; P01 Lemma A.11 -/

public section

namespace QL

open Matrix Ket Real Klein

/-! ## One coordinate -/

/-- A better bound for the digits of `x` may be given. -/
theorem PolyU.kleinHalf {Γ : Ctx} {aSq x : Γ.ι → ℚ} (ha : Poly Γ aSq) (ha' : PBd Γ fun i => ⌈aSq i⌉₊) (hx : Poly Γ x)
    (brief : Brief Γ x := .of_poly hx) : PolyU Γ fun i => kleinHalf (aSq i) (x i) := by
  have log : PolyU Γ fun i => ceilLog (x i) := .resize_un (by poly) brief.ceilLog
  have bound (i) : Nat.sqrt (⌈4 * aSq i * ceilLog (x i)⌉₊ - 1) ≤ ⌈aSq i⌉₊ + ceilLog (x i) := by
    refine (Nat.sqrt_le_sqrt ((Nat.sub_le ..).trans (Nat.ceil_le.2 ?_))).trans_eq (Nat.sqrt_eq _)
    have := Nat.le_ceil (aSq i)
    generalize ceilLog (x i) = n
    push_cast
    nlinarith [sq_nonneg ((⌈aSq i⌉₊ : ℚ) - n), n.cast_nonneg (α := ℚ)]
  exact (PolyU.of_bd (by poly) ((ha'.add log.bd).of_le bound)).un_add (.const (UnaryNumber.mk 3))

theorem PolyU.kleinWidth {Γ : Ctx} {m K n : Γ.ι → ℕ} (hm : PolyU Γ m) (hK : PolyU Γ K) (hn : PolyU Γ n) :
    PolyU Γ fun i => kleinWidth (m i) (K i) (n i) := by poly [QL.kleinWidth]

/-- The Gram-Schmidt coefficients and squared lengths are computed in polynomial time. -/
abbrev Klein.Tables (Γ : Ctx) {m : Γ.ι → ℕ} (G : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℚ) : Prop :=
  Poly Γ fun j => (of (gsMu (G j)), gsSq (G j))

namespace Poly

variable {Γ : Ctx} {m w : Γ.ι → ℕ} {aSq sSq : Γ.ι → ℚ} {G : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℚ}
  {i : ∀ j, Fin (m j)} (ha : Poly Γ aSq) (tables : Tables Γ G) (hs : Poly Γ sSq) (hi : Poly Γ i) (hm : PBd Γ m)

theorem bitsInt {g : Γ.ι → ℕ} {x : ∀ j, Bits (g j)} (hx : Poly Γ x) : Poly Γ fun j => ((x j).val : ℤ) :=
  (hx.bits_val.resize (((PBd.const 2).mul hx.leafCount).of_le fun j => by
    have := leafCount_nat_le_of_lt (x j).val_lt; have := (Enumeration.card_fin _).ge.trans_lt (card_lt_leafCount (x j))
    omega)).int_natCast

include tables hi hm in
private theorem muColumn : Poly Γ fun j k => QL.gsMu (G j) k (i j) :=
  have entry : Poly (Γ.all fun j => Fin (m j)) fun p => QL.gsMu (G p.1) p.2.1 (i p.1) :=
    tables.fst.weaken.mapp var hi.weaken
  (lam tables.snd.enum_of_fun entry).resize_small
    (.finPi hm ((Small.fin hm).image (f := fun j k => QL.gsMu (G j) k (i j)) entry)) fun _ k => ⟨k, trivial, rfl⟩

/-- The center `cᵢ`, from the coefficients and the registers that hold the coordinates. -/
theorem shift {μ : ∀ j, Fin (m j) → ℚ} {z : ∀ j, Fin (m j) → ZMod (2 ^ w j)} (hμ : Poly Γ μ) (hz : Poly Γ z) :
    Poly Γ fun j => shift (μ j) (z j) :=
  have hz : Poly Γ fun j k => ((z j k).valMinAbs : ℚ) :=
    (hz.fun_map (φ := fun _ x => (x.valMinAbs : ℚ)) var.zmod_valMinAbs.rat_intCast :)
  (dotProduct (R := fun _ => ℚ) (const 1) hμ hz :)

section
variable (length : Poly Γ fun j => QL.gsSq (G j) (i j))
include ha hs length

omit ha in
private theorem brief_ratio : Brief Γ fun j => sSq j / QL.gsSq (G j) (i j) := by poly

private theorem exponent : PolyU Γ fun j => exponent (aSq j) (G j) (sSq j) (i j) :=
  .resize_un (by poly [Klein.exponent, kleinExp]) (Brief.log (by poly [brief_ratio hs length]) 4)

omit ha in
private theorem kleinScale (power : PolyU Γ fun j => Klein.exponent (aSq j) (G j) (sSq j) (i j)) :
    Poly Γ fun j => width (aSq j) (G j) (sSq j) (i j) :=
  Brief.resize (by poly [width, brief_ratio hs length, power.bd]) (by poly [width])

end

include ha tables hs hi hm in
/-- The numbers `kᵢ`, `sᵢ'²` and `μ_{ji}`, read off the tables; `kᵢ` is computed once. -/
private theorem kleinData : Poly Γ fun j =>
    (Klein.exponent (aSq j) (G j) (sSq j) (i j), width (aSq j) (G j) (sSq j) (i j), fun k => QL.gsMu (G j) k (i j)) :=
  have numbers : Poly Γ fun j => (Klein.exponent (aSq j) (G j) (sSq j) (i j), width (aSq j) (G j) (sSq j) (i j)) :=
    (tables.snd.app hi).share fun length => Poly.share (exponent ha.weaken hs.weaken length) fun power =>
      (PolyU.toPoly power).mk (kleinScale hs.weaken⁺ length.weaken power)
  numbers.share fun numbers => numbers.fst.mk (numbers.snd.mk (muColumn tables hi hm).weaken)

end Poly

namespace Poly

variable {Γ : Ctx} {m K w d n k : Γ.ι → ℕ} {σ' c : Γ.ι → ℚ} {i : ∀ j, Fin (m j)}

private theorem offset {u : Γ.ι → ℤ} (hk : PolyU Γ k) (hc : Poly Γ c) (hu : Poly Γ u) :
    Poly Γ fun j => offset (k j) (c j) (u j) :=
  Brief.resize (by poly [Klein.offset, hk.bd]) (by poly [Klein.offset])

private theorem kleinArg {t : Γ.ι → ℕ} (hσ : Poly Γ σ') (hn : PolyU Γ n) (hc : Poly Γ c) (ht : Poly Γ t)
    (window : ∀ j, t j < 2 * n j) : Poly Γ fun j => kleinArg (n j) (σ' j) (c j) (t j) :=
  have length : PBd Γ fun j => 2 * n j := by poly [hn.bd]
  have place := ht.resize_small (.nat_size length.lg) fun j => Nat.size_le_size (window j).le
  Brief.resize (by poly [QL.kleinArg, hn.bd]) (by poly [QL.kleinArg])

theorem kleinWeight {ω : Γ.ι → ℚ → ℚ} {t : Γ.ι → ℕ} (hσ : Poly Γ σ') (nonneg : ∀ j, 0 ≤ σ' j)
    (hω : Poly (Γ.ext (fun _ => ℚ) fun _ x => 0 ≤ x) fun p => ω p.1 p.2.1) (hn : PolyU Γ n) (hc : Poly Γ c)
    (ht : Poly Γ t) : Poly Γ fun j => kleinWeight (ω j) (n j) (σ' j) (c j) (t j) := by
  have inside := Ctx.Le.refl.sub (Γ := Γ) (R := fun j => t j < 2 * n j)
  have arg := kleinArg (hσ.le inside) (hn.le inside) (hc.le inside) (ht.le inside) fun p => p.2
  exact ite (by poly) (hω.feed (f := ω) inside arg fun p => div_nonneg (sq_nonneg _) (nonneg _)) (const 0)

variable (hk : PolyU Γ k) (hi : Poly Γ i) {x : ∀ j, Regs (m j) (K j) (w j) (d j)} (hx : Poly Γ x)
include hk hi hx

private theorem low : Poly Γ fun j => low (i j) (k j) (x j) := by
  have hK : PolyU Γ K := hx.snd.fst.enum_of_fun.un
  simp only [Klein.low]
  poly

variable (hn : PolyU Γ n) (hc : Poly Γ c)
include hn hc

private theorem entry : Poly Γ fun j =>
    (Pi.single (i j) (entry (n j) (k j) (c j) (x j) : ZMod _) : Fin (m j) → ZMod (2 ^ w j)) := by
  have modulus := (hx.fst.app hi).zmod_modulus
  have value : Poly Γ fun j => Klein.entry (n j) (k j) (c j) (x j) := by
    poly [Klein.entry, hx.snd.fst.bitsInt, hx.snd.snd.bitsInt]
  exact pi_single hx.fst.enum_of_fun hi (modulus.zmod_intCast value) modulus.zmod_zero

private derive_poly write unwrite [entry hk hi hx hn hc] given (n₀ := n), (c' := c)

private theorem erase : Poly Γ fun j => erase (n j) (i j) (k j) (c j) (x j) := by
  have hd : PolyU Γ d := hx.snd.snd.enum_of_fun.un
  have low := low hk hi hx
  simp only [Klein.erase]
  poly

end Poly

section
variable [Extra] {Q : QCtx} (hQ : Q.Ok) {m K w d n q : Q.par.ι → ℕ} (hm : PolyU Q.par m)
  (hK : PolyU Q.par K) (hw : PolyU Q.par w) (hd : PBd Q.par d) (hn : PolyU Q.par n) {i : ∀ j, Fin (m (Q.π j))}
  (hi : Poly Q.all i) {k : Q.all.ι → ℕ} (hk : PolyU Q.all k) {μ : ∀ j, Fin (m (Q.π j)) → ℚ}
  (diagonal : ∀ j, μ j (i j) = 0) {rev : Prop}
include hQ hm hw hK hd hn hi hk diagonal

/-- The replacement; registers hold `cᵢ` and `cᵢ'`. -/
private theorem Klein.stg_replace {c c' : Q.all.ι → ℚ} (hc' : Poly Q.all c') : QStg Q rev
    (fun j x => shift (μ j) x.1 = c j ∧ offset (k j) (c j) (Bits.val x.2.1) = c' j)
    (fun j x => shift (μ j) x.1 = c j ∧ offset (k j) (c j) (Bits.val (low (i j) (k j) x)) = c' j)
    fun j => replace (K := K (Q.π j)) (w := w (Q.π j)) (d := d (Q.π j)) (n (Q.π j)) (i j) (k j) (c' j) := by
  have reg {P} : Q.Occ (fun j => Regs (m (Q.π j)) (K (Q.π j)) (w (Q.π j)) (d (Q.π j))) P := by staged
  have hn := hQ.poly hn
  refine .seq (.tidy <| .writes ((QStg.equiv hQ reg (fun j => unwrite _ (i j) (k j) (c' j)) reg ?_ ?_
    (fun _ => unwrite_write _ _) fun _ => write_unwrite _ _).iff (fun _ _ => .rfl) fun j _ =>
      and_congr_left' (by rw [unwrite, shift_sub_single (diagonal j)])) [false] fun _ _ _ => rfl)
    (.cleaned <| .writesCopy (.equiv hQ reg (fun j => erase _ (i j) (k j) (c' j)) reg ?_ ?_
      (fun _ => erase_erase _ _) fun _ => erase_erase _ _) Poly.var.snd)
  · exact write.poly hk.weaken hi.weaken .var hn.weaken hc'.weaken
  · exact unwrite.poly hk.weaken hi.weaken .var hn.weaken hc'.weaken
  · exact .erase hk.weaken hi.weaken .var hn.weaken hc'.weaken
  · exact .erase hk.weaken hi.weaken .var hn.weaken hc'.weaken

omit hn hi diagonal in
private theorem Klein.stg_superpose [Extra.Had] {P : ∀ j, (Fin (m (Q.π j)) → ZMod (2 ^ w (Q.π j))) → Prop} :
    QStg Q rev (fun j x => P j x.1) (fun j x => P j x.1) fun j =>
      superpose (K := K (Q.π j)) (w := w (Q.π j)) (d := d (Q.π j)) (k j) := by
  have gates : QStg Q rev ⊤ ⊤ fun j => .each (K (Q.π j)) fun b => .hadamardIf (b < k j) := by
    staged [QStg.hadamardIf]
  exact ((gates.before_all (by staged)).second (R := P) (by staged)).iff (by simp) (by simp)

omit hm hK hw hd hi hk diagonal in
private theorem Klein.stg_spread (hq : PolyU Q.par q) (hd' : PolyU Q.par fun i => 2 ^ d i) {ω : Q.par.ι → ℚ → ℚ}
    (hω : Poly (Q.all.ext (fun _ => ℚ) fun _ x => 0 ≤ x) fun p => ω (Q.π p.1) p.2.1) {σ' c' : Q.all.ι → ℚ}
    (hσ : Poly Q.all σ') (nonneg : ∀ j, 0 ≤ σ' j) (hc' : Poly Q.all c') :
    QStg Q rev ⊤ ⊤ fun j => spread (d := d (Q.π j)) (n (Q.π j)) (q (Q.π j)) (ω (Q.π j)) (σ' j) (c' j) :=
  have weights : Poly Q.all fun j =>
      (List.range (2 * n (Q.π j))).map (kleinWeight (ω (Q.π j)) (n (Q.π j)) (σ' j) (c' j)) :=
    (Poly.list_range (hQ.poly (Poly.un_mul (.const (UnaryNumber.mk 2)) hn))).list_map
      (.kleinWeight hσ.weaken (nonneg ·.1)
      (hω.feed (f := fun j => ω (Q.π j)) Ctx.Le.refl.ext⁺ .var fun p => p.2.2) (hQ.poly hn).weaken hc'.weaken .var)
  .given_share hQ weights fun held => .grover (hQ.ext weights.small) hq hd' (held.weaken.list_getD .var (.const 0))

variable {N : Q.all.ι → Type} [∀ j, Enc (N j)] [∀ j, Enc.Injective (N j)] (hN : Q.Reg N)
  {state : ∀ j, ℚ → Staged (Bits (d (Q.π j)) × N j) (Bits (d (Q.π j)) × N j)}
include hN

omit hn hi hk diagonal in
/-- The registers of `z` and `uᵢ` are set apart. -/
private theorem Klein.stg_apart {P : ∀ j, (Fin (m (Q.π j)) → ZMod (2 ^ w (Q.π j))) × Bits (K (Q.π j)) → Prop}
    {C} (hC : QStg Q rev (fun j x => P j x.1) (fun j x => P j x.1) C) :
    QStg Q rev (fun j x => P j (x.1.1, x.1.2.1)) (fun j x => P j (x.1.1, x.1.2.1)) fun j => .through
      (fun x : Regs (m (Q.π j)) (K (Q.π j)) (w (Q.π j)) (d (Q.π j)) × N j => ((x.1.1, x.1.2.1), x.1.2.2, x.2))
      (C j) :=
  .through (.equiv hQ (by staged) (fun _ y => ((y.1.1, y.1.2, y.2.1), y.2.2)) hC.src (by poly) (by poly)
    (fun _ _ => rfl) fun _ _ => rfl) hC

/-- The part that is controlled by `cᵢ'`. -/
private theorem Klein.stg_inner {c : Q.all.ι → ℚ} (hc : Poly Q.all c)
    (prepares : ∀ {P}, (Q.ext (fun _ => ℚ) P).Ok → QStg (Q.ext (fun _ => ℚ) P) rev ⊤ ⊤ fun p => state p.1 p.2.1) :
    QStg Q rev (fun j x => shift (μ j) x.1.1 = c j) (fun j x => shift (μ j) x.1.1 = c j) fun j =>
      .computing (fun x : Regs (m (Q.π j)) (K (Q.π j)) (w (Q.π j)) (d (Q.π j)) × N j =>
        offset (k j) (c j) (Bits.val x.1.2.1)) (fun x => offset (k j) (c j) (Bits.val (low (i j) (k j) x.1)))
        fun c' => .seq (.through (fun x => ((x.1.1, x.1.2.1), x.1.2.2, x.2)) (.onSnd fun _ => state j c'))
          (.onFst fun _ => replace (n (Q.π j)) (i j) (k j) c') := by
  have low : Q.Reg fun j => Bits (K (Q.π j)) := .bits (hQ.pbd hK.bd)
  have all {P} : Q.Occ (fun j => Regs (m (Q.π j)) (K (Q.π j)) (w (Q.π j)) (d (Q.π j)) × N j) P := by staged
  have offsets := low.image (f := fun j u => offset (k j) (c j) (Bits.val u))
    (.offset hk.weaken hc.weaken Poly.var.bitsInt)
  have ok := hQ.ext offsets
  have replaces := stg_replace (rev := rev) ok hm hK hw hd hn hi.weaken hk.weaken (fun p => diagonal p.1)
    (c := fun p => c p.1) .var
  let P (p : (Q.ext _ fun j c' => ∃ u : Bits (K (Q.π j)), True ∧ c' = offset (k j) (c j) (Bits.val u)).all.ι)
      (x : (Fin (m (Q.π p.1)) → ZMod (2 ^ w (Q.π p.1))) × Bits (K (Q.π p.1))) :=
    shift (μ p.1) x.1 = c p.1 ∧ offset (k p.1) (c p.1) (Bits.val x.2) = p.2.1
  have apart := stg_apart ok hm hK hw hd hN.ext (P := P) (((prepares ok).second (R := P) (by staged)).iff
    (fun _ _ => and_iff_left trivial) fun _ _ => and_iff_left trivial)
  exact .computing hQ all all (.of_small offsets) (.offset hk.weaken hc.weaken Poly.var.fst.snd.fst.bitsInt)
    (.offset hk.weaken hc.weaken (Poly.low hk.weaken hi.weaken Poly.var.fst).bitsInt)
    (fun _ x _ => ⟨_, trivial, rfl⟩) (fun _ x _ => ⟨_, trivial, rfl⟩)
    (apart.seq ((replaces.first (.of_small hN.ext)).iff (fun _ _ => and_iff_left trivial)
      fun _ _ => and_iff_left trivial))

/-- The part that follows the computation of `kᵢ`, `sᵢ'²` and `μ_{ji}`. -/
private theorem Klein.stg_procedure [Extra.Had] (hμ : Poly Q.all μ)
    (prepares : ∀ {P P'}, ((Q.ext (fun _ => ℚ) P).ext (fun _ => ℚ) P').Ok →
      QStg ((Q.ext (fun _ => ℚ) P).ext (fun _ => ℚ) P') rev ⊤ ⊤ fun p => state p.1.1 p.2.1) :
    QStg Q rev ⊤ ⊤ fun j => procedure (K := K (Q.π j)) (w := w (Q.π j)) (n (Q.π j)) (i j) (k j) (μ j) (state j) := by
  have all : Q.Occ (fun j => Regs (m (Q.π j)) (K (Q.π j)) (w (Q.π j)) (d (Q.π j)) × N j) ⊤ := by staged
  have coords : Q.Reg fun j => Fin (m (Q.π j)) → ZMod (2 ^ w (Q.π j)) := by staged
  have shifts := coords.image (f := fun j => shift (μ j)) (.shift hμ.weaken .var)
  have ok := hQ.ext shifts
  have superposes := stg_superpose (rev := rev) ok hm hK hw hd hk.weaken (P := fun p z => shift (μ p.1) z = p.2.1)
  have inner := stg_inner ok hm hK hw hd hn hi.weaken hk.weaken (fun p => diagonal p.1) hN.ext
    (state := fun p => state p.1) .var prepares
  exact .computing hQ all all (.of_small shifts) (.shift hμ.weaken Poly.var.fst.fst) (.shift hμ.weaken Poly.var.fst.fst)
    (fun _ x _ => ⟨_, trivial, rfl⟩) (fun _ x _ => ⟨_, trivial, rfl⟩)
    ((((superposes.first (.of_small hN.ext)).iff (fun _ _ => .rfl) fun _ _ =>
      and_iff_left trivial).seq inner).iff (fun _ _ => and_comm) fun _ _ => (and_iff_right trivial).symm)

omit hk diagonal
variable {aSq : Q.par.ι → ℚ} (ha : Poly Q.par aSq) {G : ∀ j, Matrix (Fin (m (Q.π j))) (Fin (m (Q.π j))) ℚ}
  {sSq : Q.all.ι → ℚ} (tables : Tables Q.all G) (hs : Poly Q.all sSq)
include ha tables hs

/-- Step 1 for one coordinate, in the printed order. The circuit that prepares `yᵢ` reads `sᵢ'²` and `cᵢ'` from the
qubits that hold them. -/
theorem Klein.stg_coordinate [Extra.Had]
    {states : ∀ j, ℚ → ℚ → Staged (Bits (d (Q.π j)) × N j) (Bits (d (Q.π j)) × N j)}
    (prepares : ∀ {α : Q.all.ι → Type} [∀ j, Enc (α j)] {R P P'},
      let Q' := ((Q.ext α R).ext (fun _ => ℚ) P).ext (fun _ => ℚ) P'
      let σ' (p : Q'.all.ι) := width (aSq (Q.π p.1.1.1)) (G p.1.1.1) (sSq p.1.1.1) (i p.1.1.1)
      Q'.Ok → Poly Q'.all σ' → QStg Q' rev ⊤ ⊤ fun p => states p.1.1.1 (σ' p) p.2.1) :
    QStg Q rev ⊤ ⊤ fun j =>
      coordinate (K := K (Q.π j)) (w := w (Q.π j)) (n (Q.π j)) (aSq (Q.π j)) (G j) (sSq j) (i j) (states j) := by
  have power := (Poly.exponent (hQ.poly ha) hs (tables.snd.app hi)).bd
  have data := Poly.kleinData (hQ.poly ha) tables hs hi (hQ.pbd hm.bd)
  simp only [coordinate, numbers_eq]
  exact .given_share hQ data fun held => stg_procedure (hQ.ext data.small) hm hK hw hd hn hi.weaken
    (.of_bd held.fst power.weaken) (μ := fun p => (gsMu (G p.1) · (i p.1))) (fun p => gsMu_eq_zero (G p.1) le_rfl)
    hN.ext held.snd.snd fun ok => prepares ok held.snd.fst.weaken⁺

omit hN in
/-- Step 1 of the proof of Lemma A.11 for one coordinate. -/
private theorem Klein.stg_round [Extra.Had] {ε : Q.par.ι → ℚ}
    (h : ∀ j, KleinData (aSq (Q.π j)) (ε (Q.π j)) (G j) (sSq j)) (hq : PolyU Q.par q)
    (hd' : PolyU Q.par fun i => 2 ^ d i) {ω : Q.par.ι → ℚ → ℚ}
    (hω : Poly (Q.all.ext (fun _ => ℚ) fun _ x => 0 ≤ x) fun p => ω (Q.π p.1) p.2.1) : QStg Q rev ⊤ ⊤ fun j =>
      coordinate (K := K (Q.π j)) (w := w (Q.π j)) (n (Q.π j)) (aSq (Q.π j)) (G j) (sSq j) (i j)
        (spread (d := d (Q.π j)) (n (Q.π j)) (q (Q.π j)) (ω (Q.π j))) :=
  stg_coordinate hQ hm hK hw hd hn hi (by staged) ha tables hs fun ok scale =>
    stg_spread ok hn hq hd' (hω.feed (f := fun j => ω (Q.π j)) Ctx.Le.refl.ext⁺ .var fun p => p.2.2) scale
      (fun p => zero_le_one.trans ((h p.1.1.1).one_le_width _)) .var

end

/-! ## The circuit of A.11 -/

section
variable {Γ : Ctx} {m K : Γ.ι → ℕ} {aSq ε : Γ.ι → ℚ} (hm : PolyU Γ m) (ha : Poly Γ aSq)
  (ha' : PBd Γ fun i => ⌈aSq i⌉₊) (hε : Poly Γ ε)
include hm hε

private theorem Brief.eta : Brief Γ fun i => eta (m i) (ε i) := by poly [Klein.eta, hm.bd]

private theorem Poly.eta : Poly Γ fun i => eta (m i) (ε i) := (Brief.eta hm hε).resize (by poly [Klein.eta])

include ha ha'

private theorem PolyU.half : PolyU Γ fun i => half (m i) (aSq i) (ε i) :=
  kleinHalf ha ha' ((Poly.const 8).rat_div ((Poly.eta hm hε).rat_pow (.const (UnaryNumber.mk 2))))
    (by poly [Brief.eta hm hε])

private theorem PolyU.depth : PolyU Γ fun i => depth (m i) (aSq i) (ε i) :=
  have half := half hm ha ha' hε
  .resize_un (by poly [Klein.depth]) (PBd.clog_two (by poly [half.bd]))

private theorem PolyU.kleinAcc : PolyU Γ fun i => acc (m i) (aSq i) (ε i) :=
  have depth := depth hm ha ha' hε
  .resize_un (by poly [acc]) (Brief.ceilLog (by poly [hm.bd, depth.bd]))

theorem PolyU.kleinReg (hK : PolyU Γ K) : PolyU Γ fun i => kleinReg (m i) (aSq i) (ε i) (K i) :=
  kleinWidth hm hK (half hm ha ha' hε)

theorem Small.kleinAnc (hK : PBd Γ K) : Small Γ (fun i => KleinAnc (m i) (aSq i) (ε i) (K i)) fun _ _ => True :=
  (((bits hK).prod (bits (PolyU.depth hm ha ha' hε).bd)).prod (bits (.const 1))).mono
    fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial⟩

theorem Poly.kleinAnc_zero (hK : PolyU Γ K) : Poly Γ fun i => (0 : KleinAnc (m i) (aSq i) (ε i) (K i)) :=
  have z {n} (hn : PolyU Γ n) : Poly Γ fun i => (0 : Bits (n i)) := pi_zero (.fin hn) (const _)
  ((z hK).mk (z (.depth hm ha ha' hε))).mk ByBits.poly_anc_zero

private theorem Poly.weight :
    Poly (Γ.ext (fun _ => ℚ) fun _ x => 0 ≤ x) fun p => weight (m p.1) (aSq p.1) (ε p.1) p.2.1 :=
  have half := PolyU.half hm ha ha' hε
  have log : PBd Γ fun i => ceilLog (Klein.eta (m i) (ε i))⁻¹ := (Brief.eta hm hε).inv.ceilLog
  have digits : PolyU Γ fun i => ceilLog (Klein.eta (m i) (ε i))⁻¹ + 5 * (Klein.half (m i) (aSq i) (ε i) + 1) ^ 2 :=
    .resize_un (by poly [eta hm hε]) (by poly [half.bd])
  gaussQ digits.weaken var fun p => p.2.2

end

variable [Extra]

/-- The tables are computed once, before the circuit `E`, which reads them from qubits. -/
theorem QStg.onTables [Phase] {Q : QCtx} (hQ : Q.Ok) {m : Q.par.ι → ℕ}
    {G : ∀ j, Matrix (Fin (m (Q.π j))) (Fin (m (Q.π j))) ℚ} (hG : Poly Q.all G) (pos : ∀ j, (G j).PosDef) {rev : Prop}
    {A : Q.all.ι → Type} [∀ j, Enc (A j)] {E : ∀ j, Staged (A j) (A j)}
    (h : ∀ {P}, let Q' := Q.ext (fun j => Matrix (Fin (m (Q.π j))) (Fin (m (Q.π j))) ℚ × (Fin (m (Q.π j)) → ℚ)) P
      Q'.Ok → (Tables Q'.all fun p => G p.1) → QStg Q' rev ⊤ ⊤ fun p => E p.1) : QStg Q rev ⊤ ⊤ E :=
  have tables : Tables Q.all G := hG.gsTables fun j => gsSq_ne_zero (pos j)
  (h (P := fun j t => t = (of (gsMu (G j)), gsSq (G j))) (hQ.ext tables.small) (Poly.var.congr (·.2.2))).via hQ
    (.cut (P := fun j t => t = (of (gsMu (G j)), gsSq (G j))) tables fun _ => rfl)

/-- The circuit is constructed from `m`, `a²`, `ε`, `K`, `w` and reads the tables and `s²`. -/
private theorem stg_superposition {Q : QCtx} (hQ : Q.Ok) {m K w : Q.par.ι → ℕ} {aSq ε : Q.par.ι → ℚ}
    (hm : PolyU Q.par m) (ha : Poly Q.par aSq) (ha' : PBd Q.par fun i => ⌈aSq i⌉₊) (hε : Poly Q.par ε)
    (hK : PolyU Q.par K) (hw : PolyU Q.par w) {G : ∀ j, Matrix (Fin (m (Q.π j))) (Fin (m (Q.π j))) ℚ}
    {sSq : Q.all.ι → ℚ} (tables : Tables Q.all G) (hs : Poly Q.all sSq)
    (h : ∀ j, KleinData (aSq (Q.π j)) (ε (Q.π j)) (G j) (sSq j)) [Extra.Had] {rev : Prop} :
    QStg Q rev ⊤ ⊤ fun j => superposition (aSq (Q.π j)) (ε (Q.π j)) (K (Q.π j)) (w (Q.π j)) (G j) (sSq j) := by
  have hd := (PolyU.depth hm ha ha' hε).bd
  have hn := PolyU.half hm ha ha' hε
  have hq := PolyU.kleinAcc hm ha ha' hε
  have hd' : PolyU Q.par fun i => 2 ^ depth (m i) (aSq i) (ε i) := .pow_clog (.un_const 2) (by poly)
  have hω := Poly.weight (hQ.poly hm) (hQ.poly ha) (hQ.pbd ha') (hQ.poly hε)
  staged [superposition, stg_round]
  exacts [.bijection fun _ y => (y.1.1, y.1.2, y.2), fun p => ε p.1, fun p => h p.1]

/-- The assertions of Lemma A.11 in the coordinates of the basis. The registers of `uᵢ` and `zᵢ` have `K` and `w`
qubits. -/
structure Superposition : Prop where
  /-- The circuit is constructed from `m`, `a²`, `ε`, `K`, `w` and takes the Gram matrix and `s²` as input. -/
  staged : ∀ {rev : Prop} {Q : QCtx} {m K w : Q.par.ι → ℕ} {aSq ε : Q.par.ι → ℚ}
    {G : ∀ j, Matrix (Fin (m (Q.π j))) (Fin (m (Q.π j))) ℚ} {sSq : Q.all.ι → ℚ}, Q.Ok → PolyU Q.par m →
    Poly Q.par aSq → (PBd Q.par fun i => ⌈aSq i⌉₊) → Poly Q.par ε → PolyU Q.par K → PolyU Q.par w → Poly Q.all G →
    Poly Q.all sSq → (∀ j, KleinData (aSq (Q.π j)) (ε (Q.π j)) (G j) (sSq j)) →
    QStg Q rev ⊤ ⊤ fun j => superposition (aSq (Q.π j)) (ε (Q.π j)) (K (Q.π j)) (w (Q.π j)) (G j) (sSq j)
  /-- Its operator is `kleinOp`. -/
  mat : ∀ {m K w : ℕ} {aSq ε sSq : ℚ} {G : Matrix (Fin m) (Fin m) ℚ},
    (superposition aSq ε K w G sSq).mat = kleinOp aSq ε K w G sSq
  /-- For data of at most `β` bits, `K = β (β + 4)` suffices. -/
  fits : ∀ {m β : ℕ} {aSq ε sSq : ℚ} {G : Matrix (Fin m) (Fin m) ℚ}, KleinData aSq ε G sSq →
    leafCount (G, sSq, aSq) ≤ β → KleinFits aSq G sSq (kleinBits β)
  unitary : ∀ {m K w : ℕ} {aSq ε sSq : ℚ} {G : Matrix (Fin m) (Fin m) ℚ}, KleinData aSq ε G sSq →
    IsUnitary (kleinOp aSq ε K w G sSq)
  distance : ∀ {m K w : ℕ} {aSq ε sSq : ℚ} {G : Matrix (Fin m) (Fin m) ℚ}, KleinData aSq ε G sSq →
    KleinFits aSq G sSq K → kleinReg m aSq ε K ≤ w →
    gap (·, 0) (fun z j => (z j).valMinAbs) (kleinOp aSq ε K w G sSq *ᵥ ket 0)
      (squareRootState (formLaw ((sSq : ℝ)⁻¹ • G.map (Rat.cast : ℚ → ℝ)) 0)) ≤ 5 * m * exp (-π * aSq) + ε

/-- P01 Lemma A.11. -/
theorem lem_superposition [Extra.Had] : Superposition :=
  ⟨fun hQ hm ha ha' hε hK hw hG hs h => .onTables hQ hG (h · |>.pos) fun ok tables =>
    stg_superposition ok hm ha ha' hε hK hw tables hs.weaken fun p => h p.1, mat_superposition ..,
    KleinData.fits, KleinData.isUnitary, KleinData.gap_le⟩

end QL
