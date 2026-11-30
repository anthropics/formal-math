/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.GateSets.Solovay.Sequence
public import QL.Data.Matrix.Definite
public import QL.Data.Sizes.Rules
public import QL.Run.Texts.Fix

/-! # [vMW12] Theorem 4.5: the algorithm runs in polynomial time -/

public section

namespace QL.VMW12

open Matrix
open scoped Matrix.Norms.L2Operator

/-! ### Heights -/

section
variable {n : Type} [Fintype n] [DecidableEq n] {A : Mat n} {p s : ℕ}

theorem ht_of_den (den : ∀ j k, Den (2 ^ p) (A j k)) (le : ‖val A‖ ≤ 2 ^ s) : Ht (p + s) A := by
  refine ht_iff.2 ⟨2 ^ p, by positivity, Nat.pow_le_pow_right two_pos (Nat.le_add_right ..), fun j k => ⟨den j k, ?_⟩⟩
  calc ‖val A j k‖ ≤ 2 ^ s := (norm_entry_le ..).trans le
    _ ≤ (2 ^ (p + s) : ℕ) := mod_cast Nat.pow_le_pow_right two_pos (Nat.le_add_left ..)

theorem ht_trunc (le : ‖val (trunc p A)‖ ≤ 2 ^ s) : Ht (p + 1 + Nat.clog 2 (Fintype.card n) + s) (trunc p A) :=
  ht_of_den (den_trunc p A) le

theorem den_expTwo (den : ∀ j k, Den (2 ^ p) (A j k)) (j k : n) : Den (2 ^ (2 * p + 1)) (expTwo A j k) := by
  have one : Den (2 ^ (2 * p + 1)) ((1 : Mat n) j k) := by
    rw [one_apply]
    split_ifs
    exacts [mod_cast Den.intCast 1, mod_cast Den.intCast 0]
  have square : Den (2 ^ p * 2 ^ p) ((A * A) j k) := Den.sum fun i _ => (den j i).mul (den i k)
  have half : Den (2 ^ (2 * p + 1)) ((2 : QI)⁻¹ * (A * A) j k) := by
    have cancel : ((2 ^ (2 * p + 1) : ℕ) : QI) * (2⁻¹ * (A * A) j k) = (2 ^ p * 2 ^ p : ℕ) * (A * A) j k := by
      push_cast
      field_simp
      ring
    rwa [Den, cancel]
  exact (one.add ((den j k).of_dvd (pow_dvd_pow 2 (by omega)))).add half

omit [Fintype n] [DecidableEq n] in
theorem ht_realify (h : Ht s A) : Ht s (realify A) := by
  obtain ⟨d, pos, le, tame⟩ := ht_iff.1 h
  have part {q : ℚ} : d * q ∈ (⊥ : Subring ℚ) → Den d q := fun ⟨z, hz⟩ => ⟨z, hz.symm⟩
  have re (j k) : Tame d (2 ^ s) (A j k).re :=
    ⟨part (by simpa using (tame j k).den.1), (Complex.abs_re_le_norm (A j k).toC).trans (tame j k).nrm⟩
  have im (j k) : Tame d (2 ^ s) (A j k).im :=
    ⟨part (by simpa using (tame j k).den.2), (Complex.abs_im_le_norm (A j k).toC).trans (tame j k).nrm⟩
  refine ht_iff.2 ⟨d, pos, le, ?_⟩
  rintro (j | j) (k | k)
  exacts [re j k, (im j k).neg, im j k, re j k]

theorem ht_word {G : Type} [Enumeration n] [Enc n] {g : G → Mat n} {w : List G} (le : ∀ x ∈ w, leafCount (g x) ≤ s) :
    Ht (w.length * (s + Fintype.card n)) (wordProd g w) := by
  induction w with
  | nil => simpa [wordProd] using Ht.one
  | cons x w ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 le
    rw [wordProd_cons, List.length_cons, add_one_mul, ← add_assoc]
    exact (ih rest).mul ((Ht.of_leafCount _).mono first)

/-- The number of bits past the radix point in the outputs of the kernel. -/
@[expose] def kernelBits (d k : ℕ) : ℕ := 2 * (3 * k + 9 + 1 + Nat.clog 2 d) + 1

/-- The outputs of the kernel have `O(log (1 / ε))` bits. -/
theorem ht_computeVW {F : Frame n} {k : ℕ} {δ : ℝ} (hδ : δ ≤ 1) {q : Quad (specialUnitaryGroup n ℂ)}
    (close : Quad.Rel (Close δ) (computeVW F k A) q) :
    Quad.Rel (fun B _ => Ht (kernelBits (Fintype.card n) k + 1) B) (computeVW F k A) q := by
  have ht {X : Mat n} {U} (h : Close δ (expTwo (trunc (3 * k + 9) X)) U) :
      Ht (kernelBits (Fintype.card n) k + 1) (expTwo (trunc (3 * k + 9) X)) :=
    ht_of_den (den_expTwo (den_trunc _ X)) (h.norm_le.trans (by linarith))
  exact ⟨ht close.v₁, ht close.w₁, ht close.v₂, ht close.w₂⟩

end

derive_enc Frame Quad Mode

variable {Γ : Ctx} {n G : Γ.ι → Type} [∀ i, Enumeration (n i)] [∀ i, Enc (n i)] [∀ i, Enc (G i)] {A : ∀ i, Mat (n i)}
  {d m t ℓ : Γ.ι → ℕ}

/-! ### The levels -/

@[poly] theorem un_lgDim (hd : Poly Γ d) : PolyU Γ fun i => lgDim (d i) := by
  refine Poly.resize_small (by poly [lgDim]) (.un hd.leafCount) fun i => ?_
  exact (Nat.clog_le_of_le_pow ((Nat.sub_le ..).trans (lt_two_pow_leafCount (d i)).le) :)

derive_poly cConst epsZero
derive_poly expo given unary ℓ

@[poly] theorem un_depth (hd : Poly Γ d) (ht : PolyU Γ t) : PolyU Γ fun i => depth (d i) (t i) :=
  Poly.resize_small (by poly [depth]) (.un ht.bd) fun _ => depth_le ..

/-- Up to the level `L` of Algorithm 1 the numbers of bits are polynomial. -/
theorem un_trackBits (hd : Poly Γ d) (ht : PolyU Γ t) (hℓ : Poly Γ ℓ) (le : ∀ i, ℓ i ≤ depth (d i) (t i)) :
    PolyU Γ fun i => trackBits (d i) (ℓ i) := by
  have level : PolyU Γ ℓ := .of_le hℓ ht fun i => (le i).trans (depth_le ..)
  refine .of_le (n := fun i => 6 * t i + (18 + 9 * lgDim (d i))) (by poly [trackBits, fineBits]) (by poly) fun i => ?_
  have bound := inputBits_le (d i) 0 (t i)
  have mono := trackBits_mono (d i) (le i)
  simp only [inputBits, Nat.size_zero] at bound
  omega

theorem un_fineBits (hd : Poly Γ d) (ht : PolyU Γ t) (hℓ : Poly Γ ℓ) (le : ∀ i, ℓ i ≤ depth (d i) (t i)) :
    PolyU Γ fun i => fineBits (d i) (ℓ i) := by
  have level : PolyU Γ ℓ := .of_le hℓ ht fun i => (le i).trans (depth_le ..)
  exact .of_le (by poly [fineBits]) (un_trackBits hd ht hℓ le) fun _ => Nat.le_add_right ..

theorem rootBits_le_fineBits (d ℓ : ℕ) : rootBits d ℓ ≤ fineBits d ℓ :=
  ((Nat.floor_mono (half_le_self expo_pos.le)).trans (Nat.floor_le_ceil _)).trans (Nat.le_add_right ..)

theorem un_rootBits (hd : Poly Γ d) (ht : PolyU Γ t) (hℓ : Poly Γ ℓ) (le : ∀ i, ℓ i ≤ depth (d i) (t i)) :
    PolyU Γ fun i => rootBits (d i) (ℓ i) := by
  have level : PolyU Γ ℓ := .of_le hℓ ht fun i => (le i).trans (depth_le ..)
  exact .of_le (by poly [rootBits]) (un_fineBits hd ht hℓ le) fun _ => rootBits_le_fineBits ..

@[poly] theorem un_inputBits (hd : Poly Γ d) (hm : Poly Γ m) (ht : PolyU Γ t) :
    PolyU Γ fun i => inputBits (d i) (m i) (t i) := by
  refine Poly.resize_small ?_ (.un (by poly)) fun i => inputBits_le (d i) (m i) (t i)
  poly [inputBits, un_trackBits hd ht (un_depth hd ht).toPoly fun _ => le_rfl]

/-! ### The kit -/

/-- The basis states are read off the frame. -/
theorem enum_of_frame {F : ∀ i, Frame (n i)} (hF : Poly Γ F) : PolyEnum Γ n :=
  (Frame.poly_pos hF).enum_of_fun.resize ((Frame.poly_pos hF).leafCount.of_le fun i => leafCount_enum_le (F i).pos)

/-- The kit is computed in polynomial time. -/
structure Kit.Given (Γ : Ctx) {n G : Γ.ι → Type} [∀ i, Enumeration (n i)] [∀ i, Enc (n i)] [∀ i, Enc (G i)]
    (K : ∀ i, Kit (n i) (G i)) : Prop where
  frame : Poly Γ fun i => (K i).frame
  net : Poly Γ fun i => (K i).net
  radius : Poly Γ fun i => (K i).radius
  adj : Poly (Γ.all G) fun p => (K p.1).adj p.2.1
  gate : Poly (Γ.ext G fun i g => ∃ p ∈ (K i).net, g ∈ p.1) fun p => (K p.1).gate p.2.1

variable {K : ∀ i, Kit (n i) (G i)} {mode : Γ.ι → Mode}

local_rules Kit.Given

theorem Kit.Given.enum (h : Kit.Given Γ K) : PolyEnum Γ n := enum_of_frame h.frame

derive_poly calls

/-! ### Finite-precision matrices -/

/-- Matrices of polynomial height are small. -/
theorem small_ht (hn : PolyEnum Γ n) (hm : PBd Γ m) : Small Γ (fun i => Mat (n i)) fun i A => Ht (m i) A :=
  .ht (.const 1) hn hn hm

theorem poly_realify (hn : PolyEnum Γ n) (hA : Poly Γ A) : Poly Γ fun i => realify (A i) :=
  .resize_small (by poly [realify]) (.ht (.const 1) (hn.sum hn) (hn.sum hn) hA.leafCount) fun _ =>
    ht_realify (.of_leafCount _)

variable [∀ i, Enc.Injective (n i)]

@[poly] theorem poly_conjTranspose (hn : PolyEnum Γ n) (hA : Poly Γ A) : Poly Γ fun i => (A i)ᴴ := by
  exact .matrix_ext hn hn (hA.weaken.mapp .var₂ .var₁).qi_star

open scoped PRing in
/-- The product, entry by entry: only the dimension counts in the number of multiplications. -/
@[scoped poly high]
theorem poly_mul [∀ i, Fintype (n i)] {R : Γ.ι → Type} [∀ i, CommRing (R i)] [∀ i, Enc (R i)] [PRing R]
    {A B : ∀ i, Matrix (n i) (n i) (R i)} (h1 : Poly Γ fun i => (1 : R i)) (hn : PolyEnum Γ n) (hA : Poly Γ A)
    (hB : Poly Γ B) : Poly Γ fun i => A i * B i := by
  refine Poly.resize_small ?_ (.ht h1 hn hn (by poly)) fun i =>
    (Ht.of_leafCount (A i)).mul (.of_leafCount (B i))
  refine .matrix_ext hn hn ?_
  simp only [mul_apply]
  poly

@[poly] theorem poly_trunc [∀ i, Fintype (n i)] {p : Γ.ι → ℕ} (hn : PolyEnum Γ n) (hp : PolyU Γ p) (hA : Poly Γ A) :
    Poly Γ fun i => trunc (p i) (A i) := by
  have places : PolyU Γ fun i => p i + 1 + Nat.clog 2 (Fintype.card (n i)) := by poly
  refine .matrix_ext hn hn ((hA.weaken.mapp .var₁ .var₂).share fun entry => ?_)
  exact .qi_mk (poly_toPlaces places.weaken⁺ entry.qi_re) (poly_toPlaces places.weaken⁺ entry.qi_im)

/-- Lines 8-12: the matrices of the list, of height at most `m`, are multiplied by `A`. -/
theorem poly_absorb [∀ i, Fintype (n i)] {Ms : ∀ i, Track (n i)} (hn : PolyEnum Γ n) (ht : PolyU Γ t) (hA : Poly Γ A)
    (hMs : Poly Γ Ms) (levels : ∀ i, ∀ p ∈ Ms i, p.1 ≤ depth (Fintype.card (n i)) (t i)) (hm : PBd Γ m)
    (heights : ∀ i, ∀ p ∈ Ms i, ∀ M ∈ p.2, Ht (m i) M) : Poly Γ fun i =>
      (Ms i).map fun p => (p.1, p.2.map fun M => trunc (trackBits (Fintype.card (n i)) p.1) (A i * M)) := by
  have bits : PolyU (Γ.ext (fun i => ℕ × Option (Mat (n i))) fun i p => p ∈ Ms i)
      fun p => trackBits (Fintype.card (n p.1)) p.2.1.1 :=
    un_trackBits (by poly) ht.weaken (by poly) fun p => levels _ _ p.2.2
  refine hMs.list_map (.mk (.fst .var) (.option_map (.snd .var) ?_))
  refine poly_trunc hn.weaken⁺ bits.weaken (poly_mul (.const 1) hn.weaken⁺ hA.weaken⁺ ?_)
  exact Poly.var.resize_small (small_ht hn hm).weaken⁺ fun p => heights _ _ p.1.2.2 _ p.2.2

variable [∀ i, DecidableEq (n i)]

@[scoped poly high] theorem poly_diagonal {v : ∀ i, n i → QI} (hn : PolyEnum Γ n) (hv : Poly Γ v) :
    Poly Γ fun i => diagonal (v i) :=
  .matrix_ext hn hn (.ite' (Poly.var₁.eq .var₂) (hv.weaken.app .var₁) (.const 0))

@[poly] theorem poly_solve {F : ∀ i, Frame (n i)} {s : Γ.ι → ℚ} (hn : PolyEnum Γ n) (hF : Poly Γ F) (hs : Poly Γ s)
    (hA : Poly Γ A) : Poly Γ fun i => (F i).solve (s i) (A i) := by
  simp only [Frame.solve, div_eq_mul_inv]
  poly

@[poly] theorem poly_fresh {L : Γ.ι → ℕ} (hn : PolyEnum Γ n) (hL : PolyU Γ L) (hℓ : PolyU Γ ℓ) :
    Poly Γ fun i => (Kit.fresh (L i) (ℓ i) : Track (n i)) := by poly [Kit.fresh]

@[poly] private theorem poly_top {Ms : ∀ i, Track (n i)} (hn : PolyEnum Γ n) (h : Poly Γ Ms) :
    Poly Γ fun i => (Ms i).top := by poly [Track.top]

variable [∀ i, Fintype (n i)]

@[poly] theorem poly_normLe {r : Γ.ι → ℚ} (hn : PolyEnum Γ n) (hA : Poly Γ A) (hr : Poly Γ r) :
    Poly Γ fun i => NormLe (A i) (r i) := by
  have parts := hn.sum hn
  have real := poly_realify hn hA
  have scalar := Poly.smul_matrix (hr.rat_pow (.un_const 2)) (.matrix_one (.const 1) parts)
  exact (scalar.matrix_sub (poly_mul (.const 1) parts real.transpose_sq real)).posSemidef parts

section
variable {g : ∀ i, G i → Mat (n i)} {w : ∀ i, List (G i)} (hn : PolyEnum Γ n)
  (hg : Poly (Γ.ext G fun i x => x ∈ w i) fun p => g p.1 p.2.1) (hw : Poly Γ w)
include hn hg hw

omit [∀ i, Fintype (n i)] in
/-- The gates of a word are applied one after the other to a matrix whose height stays below `m`. -/
theorem poly_foldl_gates {step : ∀ i, Mat (n i) → Mat (n i) → Mat (n i)}
    (hstep : Poly (Γ.all fun i => Mat (n i) × Mat (n i)) fun p => step p.1 p.2.1.1 p.2.1.2) (hm : PBd Γ m)
    (heights : ∀ i u, u <+: w i → Ht (m i) (u.foldl (fun A x => step i (g i x) A) 1)) :
    Poly Γ fun i => (w i).foldl (fun A x => step i (g i x) A) 1 := by
  have states : Small Γ (fun i => Mat (n i)) fun i X =>
      ∃ u v, w i = u ++ v ∧ X = u.foldl (fun A x => step i (g i x) A) 1 :=
    (small_ht hn hm).mono fun i _ ⟨u, v, split, state⟩ => state ▸ heights i u ⟨v, split.symm⟩
  refine .foldl_of_length hw (.length hw) (by poly) ?_ states
  refine .feed₂ (f := step) hstep Ctx.Le.refl.ext (.atExt (f := g) hg ?_ ?member) ?_ fun _ => trivial
  case member => exact fun ⟨_, _, _, _, split, _⟩ => by simp [split]
  · exact Poly.var.snd.resize_small (Small.mem hw).weaken fun ⟨_, _, _, _, split, _⟩ => by simp [split]
  · exact Poly.var.fst.resize_small states.weaken fun ⟨_, _, u, _, split, state⟩ => ⟨u, _, split, state⟩

/-- The product of a sequence of finite-precision matrices. -/
@[poly] theorem poly_word : Poly Γ fun i => wordProd (g i) (w i) := by
  obtain ⟨b, hb, gate_le⟩ := (Small.mem hw).image (f := g) hg
  simp only [wordProd_eq_foldl]
  refine poly_foldl_gates (step := fun _ => (· * ·)) (m := fun i => (w i).length * (b i + Fintype.card (n i))) hn hg hw
    (by poly) (by poly) fun i u pre => ?_
  exact wordProd_eq_foldl (g i) u ▸
    (ht_word fun x hx => gate_le i _ ⟨x, pre.subset hx, rfl⟩).mono (Nat.mul_le_mul_right _ pre.length_le)

end

derive_poly Frame.skew Frame.ramp Frame.toFourier Frame.ofFourier Frame.split expTwo given enum n
derive_poly computeVW [Quad.map] given unary k, enum n

/-! ### The steps of compute-sequence -/

private theorem Kit.exists_of_mem_nearest {n G : Type} [Fintype n] [DecidableEq n] (K : Kit n G) {A : Mat n} {g : G}
    (h : g ∈ K.nearest A) : ∃ p ∈ K.net, g ∈ p.1 := by
  simp only [Kit.nearest] at h
  generalize found : K.net.find? _ = o at h
  cases o
  · nomatch h
  · exact ⟨_, List.mem_of_find?_eq_some found, h⟩

theorem poly_nearest (hK : Kit.Given Γ K) (hA : Poly Γ A) : Poly Γ fun i => (K i).nearest (A i) := by
  have hn := hK.enum
  have candidate : Poly (Γ.ext (fun i => List (G i) × Mat (n i)) fun i p => p ∈ (K i).net) fun p => p.2.1.2 :=
    Poly.var.snd.resize (hK.net.leafCount.weaken.of_le fun p => (Nat.le_add_left ..).trans (leafCount_le_of_mem p.2.2))
  poly [Kit.nearest]

theorem poly_leaf {flag : Γ.ι → Bool} {Ms : ∀ i, Track (n i)} (hK : Kit.Given Γ K) (ht : PolyU Γ t) (hA : Poly Γ A)
    (hmode : Poly Γ mode) (hflag : Poly Γ flag) (hMs : Poly Γ Ms)
    (levels : ∀ i, ∀ p ∈ Ms i, p.1 ≤ depth (Fintype.card (n i)) (t i)) (hm : PBd Γ m)
    (heights : ∀ i, ∀ p ∈ Ms i, ∀ M ∈ p.2, Ht (m i) M) :
    Poly Γ fun i => (K i).leaf (A i) (mode i) (flag i) (Ms i) := by
  have found := poly_nearest hK hA
  have hn := hK.enum
  have gates := hK.gate.extMono fun i g => (K i).exists_of_mem_nearest (A := A i)
  refine .mk (by poly) ((poly_word (g := fun i => (K i).gate) hn gates found).share fun product => ?_)
  refine poly_absorb hn.weaken ht.weaken ?_ hMs.weaken (fun _ => levels _) hm.weaken fun _ => heights _
  exact .ite' (by poly) product (poly_conjTranspose hn.weaken product)

/-! ### The invariant of the calls -/

section
variable {n G : Type} [Fintype n] [DecidableEq n] {K : Kit n G} {mat : G → specialUnitaryGroup n ℂ} {m t L ℓ r r' : ℕ}
  {A : Mat n} {X : specialUnitaryGroup n ℂ} {Ms Ms' : Track n}

/-- The matrices `M̂_j` are truncated. -/
private def Truncated (Ms : Track n) : Prop :=
  ∀ p ∈ Ms, ∀ M ∈ p.2, ∀ a b, Den (2 ^ (trackBits (Fintype.card n) p.1 + 1 + Nat.clog 2 (Fintype.card n))) (M a b)

private theorem Truncated.computeSequence (h : Truncated Ms) (A : Mat n) (mode : Mode) (flag : Bool) :
    Truncated (K.computeSequence L ℓ A mode flag Ms).2 := by
  induction ℓ generalizing A mode Ms with
  | zero =>
    refine List.forall_mem_map.2 fun p _ M hM => ?_
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hM
    exact den_trunc _ _
  | succ ℓ ih =>
    refine List.foldlRecOn (motive := fun s : List G × Track n => Truncated s.2) _ _ h fun s hs c _ p hp => ?_
    exact ih (List.forall_mem_cons.2 ⟨by simp, hs⟩) c.1 c.2 p (List.mem_of_mem_tail hp)

/-- Each matrix `M̂_j` is close to an operator and stays so while `r` more factors are multiplied on. -/
private def Room (r : ℕ) (Ms : Track n) : Prop :=
  ∀ p ∈ Ms, ∀ M ∈ p.2, ∃ k W, k + r ≤ 9 ^ (p.1 - 1) ∧ Close ((1 + drift (Fintype.card n) p.1) ^ k - 1) M W

private theorem Room.follows (h : Room (r + r') Ms) (follows : Follows X r Ms Ms') : Room r' Ms' := by
  induction follows with
  | nil => nofun
  | cons head _ ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 h
    refine List.forall_mem_cons.2 ⟨?_, ih rest⟩
    obtain _ | absorbs := head
    · nofun
    · rintro _ ⟨⟩
      obtain ⟨k, W, le, close⟩ := first _ rfl
      exact ⟨k + r, X * W, add_assoc k r r' ▸ le, (absorbs close).mono (le_of_eq (by ring))⟩

/-- The list of a node of level `ℓ`, with room for `r` more factors. -/
private structure Tracked (L ℓ r : ℕ) (Ms : Track n) : Prop where
  length : Ms.length + ℓ = L
  levels : ∀ p ∈ Ms, p.1 ≤ L
  truncated : Truncated Ms
  room : Room r Ms

private theorem Tracked.mono (h : Tracked L ℓ r Ms) (le : r' ≤ r) : Tracked L ℓ r' Ms :=
  { h with room p hp M hM := (h.room p hp M hM).imp fun _ => .imp fun _ => .imp_left (Nat.add_le_add_left le _).trans }

private theorem Tracked.le (h : Tracked L ℓ r Ms) : ℓ ≤ L := h.length ▸ Nat.le_add_left ..

private theorem tracked_fresh (hℓ : ℓ < L) : Tracked L ℓ (9 ^ ℓ) (Kit.fresh (n := n) L (ℓ + 1)) where
  length := by
    simp only [Kit.fresh, List.length_cons, List.length_map, List.length_range']
    omega
  levels := Kit.levels_fresh hℓ
  truncated := by
    refine List.forall_mem_cons.2 ⟨?_, List.forall_mem_map.2 fun _ _ => nofun⟩
    rintro _ ⟨⟩ a b
    rw [one_apply]
    split_ifs
    exacts [.one, .zero]
  room := by
    refine List.forall_mem_cons.2 ⟨?_, List.forall_mem_map.2 fun _ _ => nofun⟩
    rintro _ ⟨⟩
    exact ⟨0, 1, by simp, by simpa using close_one⟩

private theorem Tracked.cons (h : Tracked L (ℓ + 1) r Ms) : Tracked L ℓ r ((ℓ + 1, none) :: Ms) where
  length := by
    rw [← h.length, List.length_cons]
    ring
  levels := List.forall_mem_cons.2 ⟨h.le, h.levels⟩
  truncated := List.forall_mem_cons.2 ⟨nofun, h.truncated⟩
  room := List.forall_mem_cons.2 ⟨nofun, h.room⟩

private theorem Tracked.tail (h : Tracked L ℓ r Ms) (hℓ : ℓ < L) : Tracked L (ℓ + 1) r Ms.tail where
  length := by
    have := h.length
    rw [List.length_tail]
    omega
  levels p hp := h.levels p (List.mem_of_mem_tail hp)
  truncated p hp := h.truncated p (List.mem_of_mem_tail hp)
  room p hp := h.room p (List.mem_of_mem_tail hp)

private theorem Tracked.yields (h : Tracked L ℓ (9 ^ ℓ + r) Ms) (yields : K.Yields mat L ℓ A X) (mode : Mode)
    (flag : Bool) : Tracked L ℓ r (K.computeSequence L ℓ A mode flag Ms).2 := by
  have follows := (yields mode flag Ms h.levels).follows
  refine ⟨follows.length_eq ▸ h.length, ?_, h.truncated.computeSequence A mode flag, h.room.follows follows⟩
  exact (follows.levels_le_iff L).2 h.levels

private theorem Tracked.foldl {cs : List (Mat n × Mode)} {s : List G × Track n} {flag : Bool}
    (h : Tracked L (ℓ + 1) (cs.length * 9 ^ ℓ + r) s.2) (each : ∀ c ∈ cs, ∃ X, K.Yields mat L ℓ c.1 X) :
    Tracked L (ℓ + 1) r (cs.foldl (Kit.relay (K.computeSequence L ℓ) (ℓ + 1) flag) s).2 := by
  induction cs generalizing s with
  | nil => simpa using h
  | cons c cs ih =>
    obtain ⟨⟨X, yields⟩, rest⟩ := List.forall_mem_cons.1 each
    rw [List.length_cons, add_one_mul, add_comm _ (9 ^ ℓ), add_assoc] at h
    exact ih ((h.cons.yields yields c.2 flag).tail h.le) rest

/-- A bound for the heights of the matrices `M̂_j`. -/
private def trackCap (d L : ℕ) : ℕ := trackBits d L + 1 + Nat.clog 2 d + 1

private theorem Tracked.ht (h : Tracked L ℓ r Ms) : ∀ p ∈ Ms, ∀ M ∈ p.2, Ht (trackCap (Fintype.card n) L) M := by
  intro p hp M hM
  obtain ⟨k, W, le, close⟩ := h.room p hp M hM
  have error_le := (one_add_drift_pow_le (d := Fintype.card n) ((Nat.le_add_right k r).trans le)).trans
    eps_div_cConst_le_one
  refine ht_of_den (fun a b => (h.truncated p hp M hM a b).two_pow ?_) (close.norm_le.trans (by linarith))
  gcongr
  exact trackBits_mono _ (h.levels p hp)

private theorem Tracked.ht_top (h : Tracked L ℓ r Ms) : Ht (trackCap (Fintype.card n) L) Ms.top := by
  obtain _ | ⟨⟨j, _ | M⟩, rest⟩ := Ms
  exacts [Ht.one.mono (Nat.zero_le _), Ht.one.mono (Nat.zero_le _), h.ht (j, some M) List.mem_cons_self M rfl]

omit [Fintype n] [DecidableEq n] in
private theorem prefix_foldl_relay (run : Mat n → Mode → Bool → Track n → List G × Track n) (flag : Bool)
    (cs : List (Mat n × Mode)) (s : List G × Track n) : s.1 <+: (cs.foldl (Kit.relay run ℓ flag) s).1 :=
  List.foldlRecOn (motive := fun s' : List G × Track n => s.1 <+: s'.1) _ _ List.prefix_rfl fun _ h _ _ =>
    h.trans (List.prefix_append ..)

/-- The arguments of compute-sequence. -/
private structure Call (n : Type) where
  level : ℕ
  input : Mat n
  mode : Mode
  flag : Bool
  track : Track n

/-- The procedure compute-sequence on the tuple of its arguments. -/
private noncomputable def Kit.run (K : Kit n G) (L : ℕ) (x : Call n) : List G × Track n :=
  K.computeSequence L x.level x.input x.mode x.flag x.track

/-- The call on line 16. -/
private def Call.first (L : ℕ) (x : Call n) : Call n :=
  ⟨x.level - 1, trunc (fineBits (Fintype.card n) (x.level - 1)) x.input, .forward, false, Kit.fresh L x.level⟩

/-- The arguments of the calls on lines 19-29, from the list `back` that is returned on line 16. -/
private def Kit.plan (K : Kit n G) (x : Call n) (back : Track n) : List (Mat n × Mode) :=
  calls (trunc (fineBits (Fintype.card n) (x.level - 1)) x.input)
    (computeVW K.frame (rootBits (Fintype.card n) (x.level - 1)) (x.input * back.topᴴ)) x.mode

/-- One of the calls on lines 19-29. -/
private def Call.child (x : Call n) (Ms : Track n) (c : Mat n × Mode) : Call n :=
  ⟨x.level - 1, c.1, c.2, x.flag, (x.level, none) :: Ms⟩

/-- The output and the list after the calls `u`. -/
private noncomputable def Kit.after (K : Kit n G) (L : ℕ) (x : Call n) (u : List (Mat n × Mode)) : List G × Track n :=
  u.foldl (Kit.relay (K.computeSequence L (x.level - 1)) x.level x.flag) ([], x.track)

private theorem Kit.run_eq (x : Call n) : K.run L x =
    if x.level = 0 then K.leaf x.input x.mode x.flag x.track else K.after L x (K.plan x (K.run L (x.first L)).2) := by
  obtain ⟨_ | ℓ, _⟩ := x <;> rfl

/-- A bound for the heights of the matrices that are passed on below the level `L`. -/
private def heightCap (d L : ℕ) : ℕ := kernelBits d (trackBits d L) + 1

/-- The matrix `A` approximates an operator as the level `ℓ` requires, with few bits. -/
private structure Input (L h ℓ : ℕ) (A : Mat n) : Prop where
  close : ∃ U, Close (eps (Fintype.card n) ℓ / cConst (Fintype.card n)) A U
  ht : Ht (h + heightCap (Fintype.card n) L) A

/-- What is known of the arguments of every call. -/
private structure Call.Ok (L h : ℕ) (x : Call n) : Prop where
  input : Input L h x.level x.input
  track : Tracked L x.level (9 ^ x.level) x.track

variable {h : ℕ}

private theorem fineBits_le (hℓ : ℓ ≤ L) (d : ℕ) : fineBits d ℓ ≤ trackBits d L :=
  (Nat.le_add_right ..).trans (trackBits_mono d hℓ)

private theorem Input.trunc (hA : Input L h (ℓ + 1) A) (hℓ : ℓ ≤ L) :
    Input L h ℓ (trunc (fineBits (Fintype.card n) ℓ) A) := by
  obtain ⟨U, close⟩ := hA.close
  have norm_le := close.trunc_fineBits.norm_le.trans (add_le_add le_rfl eps_div_cConst_le_one)
  refine ⟨⟨U, close.trunc_fineBits⟩, (ht_trunc (s := 1) (norm_le.trans_eq (by norm_num))).mono ?_⟩
  have bits_le := fineBits_le hℓ (Fintype.card n)
  unfold heightCap kernelBits
  omega

private theorem Call.Ok.first {x : Call n} (ok : x.Ok L h) (inner : x.level ≠ 0) : (x.first L).Ok L h := by
  obtain ⟨_ | ℓ, _⟩ := x
  · exact absurd rfl inner
  · exact ⟨ok.input.trunc (Nat.le_of_succ_le ok.track.le), tracked_fresh ok.track.le⟩

variable (hK : K.Valid mat m) (gates : ∀ g, Close (2⁻¹ ^ inputBits (Fintype.card n) m t) (K.gate g) (mat g))
  (hL : L = depth (Fintype.card n) t)
include hK gates hL

private theorem Call.Ok.tracked_run {x : Call n} (ok : x.Ok L h) : Tracked L x.level 0 (K.run L x).2 := by
  subst hL
  obtain ⟨U, close⟩ := ok.input.close
  obtain ⟨X, -, yields⟩ := Kit.exists_yields hK gates ok.track.le close
  exact Tracked.yields ok.track yields ..

private theorem Call.Ok.plan {x : Call n} (ok : x.Ok L h) (inner : x.level ≠ 0) :
    ∀ c ∈ K.plan x (K.run L (x.first L)).2, Input L h (x.level - 1) c.1 := by
  subst hL
  obtain ⟨_ | ℓ, A, mode, _⟩ := x
  · exact absurd rfl inner
  have hℓ := Nat.le_of_succ_le ok.track.le
  obtain ⟨U, close⟩ := ok.input.close
  obtain ⟨Υ, near, yields⟩ := Kit.exists_yields hK gates hℓ close.trunc_fineBits
  obtain ⟨q, kernel, -⟩ := Kit.exists_rel_computeVW hK close (yields.close_top ok.track.le) near
  have heights := ht_computeVW eps_div_cConst_le_one kernel
  have cap : kernelBits (Fintype.card n) (rootBits (Fintype.card n) ℓ) + 1 ≤
      h + heightCap (Fintype.card n) (depth (Fintype.card n) t) := by
    have bits_le := (rootBits_le_fineBits ..).trans (fineBits_le hℓ (Fintype.card n))
    unfold heightCap kernelBits
    omega
  exact forall_mem_calls (ok.input.trunc hℓ) ⟨⟨_, kernel.v₁⟩, heights.v₁.mono cap⟩ ⟨⟨_, kernel.w₁⟩, heights.w₁.mono cap⟩
    ⟨⟨_, kernel.v₂⟩, heights.v₂.mono cap⟩ ⟨⟨_, kernel.w₂⟩, heights.w₂.mono cap⟩ mode

private theorem Call.Ok.tracked_after {x : Call n} (ok : x.Ok L h) (inner : x.level ≠ 0) {u v}
    (split : K.plan x (K.run L (x.first L)).2 = u ++ v) :
    Tracked L x.level (v.length * 9 ^ (x.level - 1)) (K.after L x u).2 := by
  have inputs := ok.plan hK gates hL inner
  have count : 9 = u.length + v.length := by rw [← List.length_append, ← split, Kit.plan, length_calls]
  subst hL
  obtain ⟨_ | ℓ, _⟩ := x
  · exact absurd rfl inner
  refine Tracked.foldl (mat := mat) (ok.track.mono (le_of_eq ?_)) fun c hc => ?_
  · exact (add_mul ..).symm.trans (count ▸ (pow_succ' 9 ℓ).symm)
  · obtain ⟨U, close⟩ := (inputs c (split ▸ List.mem_append_left v hc)).close
    exact (Kit.exists_yields hK gates (Nat.le_of_succ_le ok.track.le) close).imp fun _ => And.right

private theorem Call.Ok.child {x : Call n} (ok : x.Ok L h) (inner : x.level ≠ 0) {u c v}
    (split : K.plan x (K.run L (x.first L)).2 = u ++ c :: v) :
    (x.child (K.after L x u).2 c).Ok L h := by
  have tracked := ok.tracked_after hK gates hL inner split
  refine ⟨ok.plan hK gates hL inner c (by simp [split]), ?_⟩
  obtain ⟨_ | ℓ, _⟩ := x
  · exact absurd rfl inner
  · exact tracked.cons.mono (Nat.le_mul_of_pos_left _ v.length.succ_pos)

end

/-! ### The recursion -/

derive_enc Call

variable {L : Γ.ι → ℕ} {mat : ∀ i, G i → specialUnitaryGroup (n i) ℂ}

section
omit [∀ i, Enc.Injective (n i)] [∀ i, DecidableEq (n i)]
variable (ht : PolyU Γ t) (hL : ∀ i, L i = depth (Fintype.card (n i)) (t i))
include ht hL

private theorem un_lastBits (hn : PolyEnum Γ n) : PolyU Γ fun i => trackBits (Fintype.card (n i)) (L i) := by
  poly [un_trackBits]

private derive_poly bd trackCap [un_lastBits] given (d := Fintype.card n), enum n

private theorem small_input {h : Γ.ι → ℕ} (hn : PolyEnum Γ n) (hh : PBd Γ h) :
    Small Γ (fun i => Mat (n i)) fun i M => Ht (h i + heightCap (Fintype.card (n i)) (L i)) M := by
  have bits := un_lastBits ht hL hn
  exact small_ht hn (hh.add (by poly [heightCap, kernelBits]))

variable [∀ i, DecidableEq (n i)]

private theorem small_track (hn : PolyEnum Γ n) :
    Small Γ (fun i => Track (n i)) fun i Ms => ∃ ℓ r, Tracked (L i) ℓ r Ms := by
  have matrices := small_ht hn (trackCap.bd ht hL hn)
  refine Small.mono ?_ fun i Ms ⟨ℓ, r, h⟩ => And.intro ((Nat.le_add_right _ ℓ).trans h.length.le)
    fun p hp => And.intro (h.levels p hp) (h.ht p hp)
  size

private theorem small_call {h : Γ.ι → ℕ} (hn : PolyEnum Γ n) (hh : PBd Γ h) :
    Small Γ (fun i => Call (n i)) fun i => Call.Ok (L i) (h i) := by
  have inputs := small_input ht hL hn hh
  obtain ⟨b, hb, tracks⟩ := small_track ht hL hn
  have parts : Small Γ (fun i => Call (n i)) fun i x => x.level ≤ L i ∧
      Ht (h i + heightCap (Fintype.card (n i)) (L i)) x.input ∧ leafCount x.track ≤ b i := by size
  exact parts.mono fun i x ok => ⟨ok.track.le, ok.input.ht, tracks i x.track ⟨_, _, ok.track⟩⟩

/-- The matrix of a call is smaller than the call. -/
private theorem poly_input {h : Γ.ι → ℕ} {x : ∀ i, Call (n i)} (hn : PolyEnum Γ n) (hh : PBd Γ h) (hx : Poly Γ x)
    (ok : ∀ i, (x i).Ok (L i) (h i)) : Poly Γ fun i => (x i).input :=
  (Call.poly_input hx).resize_small (small_input ht hL hn hh) fun i => (ok i).input.ht

private theorem small_output (hK : Kit.Given Γ K) :
    Small Γ (fun i => List (G i)) fun i w => ∃ x : Call (n i), x.level ≤ L i ∧ w <+: ((K i).run (L i) x).1 := by
  have labels : Poly Γ fun i => (K i).net.flatMap fun p => p.1 ++ p.1.map (K i).adj := by poly
  have length : PBd Γ fun i => 9 * (t i + 1) ^ 6 * leafCount (K i).net := by poly
  refine ((Small.mem labels).list length).mono fun i w ⟨x, level_le, pre⟩ => ⟨?_, fun g hg => ?_⟩
  · calc w.length ≤ ((K i).run (L i) x).1.length := pre.length_le
      _ ≤ 9 ^ x.level * leafCount (K i).net :=
        Kit.length_computeSequence_le (fun p hp => by size [leafCount_le_of_mem hp]) ..
      _ ≤ 9 ^ L i * leafCount (K i).net := by gcongr
      _ ≤ 9 * (t i + 1) ^ 6 * leafCount (K i).net :=
        Nat.mul_le_mul_right _ (hL i ▸ pow_depth_le (by norm_num) (by norm_num))
  · refine Kit.mem_computeSequence (P := (· ∈ _)) (fun p hp g' hg' => ?_) _ _ _ _ g (pre.subset hg)
    exact ⟨List.mem_flatMap_of_mem hp (List.mem_append_left _ hg'),
      List.mem_flatMap_of_mem hp (List.mem_append_right _ (List.mem_map_of_mem hg'))⟩

end

/-- The object `a i` is computed by calls of compute-sequence; a call at the level `ℓ` has the weight `11^ℓ`. -/
private abbrev Recursive (Γ : Ctx) {n G : Γ.ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, Enumeration (n i)] [∀ i, Enc (n i)] [∀ i, Enc (G i)] (K : ∀ i, Kit (n i) (G i)) (L h c : Γ.ι → ℕ)
    (a : ∀ i, List (G i) × Track (n i)) : Prop :=
  Calls Γ (fun i => (K i).run (L i)) (fun i => Call.Ok (L i) (h i)) (fun _ y => 11 ^ y.level) c a

omit [∀ i, Enc.Injective (n i)] in
/-- One of the calls on lines 19-29. -/
private theorem recursive_relay {h : Γ.ι → ℕ} {x : ∀ i, Call (n i)} {s : ∀ i, List (G i) × Track (n i)}
    {c : ∀ i, Mat (n i) × Mode} (hx : Poly Γ x) (hs : Poly Γ s) (hc : Poly Γ c)
    (ok : ∀ i, ((x i).child (s i).2 (c i)).Ok (L i) (h i)) : Recursive Γ K L h (fun i => 11 ^ ((x i).level - 1))
      fun i => Kit.relay ((K i).computeSequence (L i) ((x i).level - 1)) (x i).level (x i).flag (s i) (c i) := by
  have call : Recursive Γ K L h (fun i => 11 ^ ((x i).level - 1)) fun i =>
      (K i).run (L i) ((x i).child (s i).2 (c i)) :=
    .call (x := fun i => (x i).child (s i).2 (c i)) (by poly [Call.child]) ok
  exact call.andThen (g := fun i r => ((s i).1 ++ r.1, r.2.tail)) (by poly)

section
variable {h : Γ.ι → ℕ} (hK : Kit.Given Γ K) (ht : PolyU Γ t) (hh : PBd Γ h)
  (hL : ∀ i, L i = depth (Fintype.card (n i)) (t i))
  (valid : ∀ i, (K i).Valid (mat i) (m i))
  (gates : ∀ i g, Close (2⁻¹ ^ inputBits (Fintype.card (n i)) (m i) (t i)) ((K i).gate g) (mat i g))
include hK ht hh hL valid gates

/-- The nine calls on lines 19-29. -/
private theorem recursive_after {x : ∀ i, Call (n i)} {back : ∀ i, Track (n i)} (hx : Poly Γ x) (hback : Poly Γ back)
    (ok : ∀ i, (x i).Ok (L i) (h i)) (inner : ∀ i, (x i).level ≠ 0)
    (returned : ∀ i, ((K i).run (L i) ((x i).first (L i))).2 = back i) :
    Recursive Γ K L h (fun i => 9 * 11 ^ ((x i).level - 1)) fun i =>
      (K i).after (L i) (x i) ((K i).plan (x i) (back i)) := by
  have hn := hK.enum
  have input := poly_input ht hL hn hh hx ok
  have top : Poly Γ fun i => (back i).top := (poly_top hn hback).resize_small (small_ht hn (trackCap.bd ht hL hn))
    fun i => returned i ▸ (((ok i).first (inner i)).tracked_run (valid i) (gates i) (hL i)).ht_top
  have below i : (x i).level - 1 ≤ depth (Fintype.card (n i)) (t i) := (Nat.sub_le ..).trans (hL i ▸ (ok i).track.le)
  have fine := un_fineBits (by poly) ht (by poly) below
  have root := un_rootBits (by poly) ht (by poly) below
  have inputs : Small Γ (fun i => Mat (n i) × Mode) fun i c => Input (L i) (h i) ((x i).level - 1) c.1 :=
    ((small_input ht hL hn hh).prod (by size : Small Γ (fun _ => Mode) fun _ _ => True)).mono fun _ _ c =>
      ⟨c.ht, trivial⟩
  have plan : Poly Γ fun i => (K i).plan (x i) (back i) :=
    Poly.resize_small (by poly [Kit.plan]) (inputs.list (.const 9)) fun i =>
      ⟨(length_calls ..).le, returned i ▸ (ok i).plan (valid i) (gates i) (hL i) (inner i)⟩
  have states := (small_output ht hL hK).prod (small_track ht hL hn)
  refine (Calls.foldl (g := fun i => Kit.relay ((K i).computeSequence (L i) ((x i).level - 1)) (x i).level (x i).flag)
    (s := fun i => ([], (x i).track)) (d := fun i _ _ => 11 ^ ((x i).level - 1)) plan
    ((PBd.const 9).of_le fun _ => (length_calls ..).le) (by poly) ?round
    (states.mono ?state)).mono fun _ => by
      simp only [foldCost_const, List.map_const', List.sum_replicate_nat, Kit.plan, length_calls, le_refl]
  case state =>
    rintro i _ ⟨u, v, split, rfl⟩
    rw [← returned] at split
    refine ⟨⟨x i, (ok i).track.le, ?_⟩, _, _, (ok i).tracked_after (valid i) (gates i) (hL i) (inner i) split⟩
    rw [Kit.run_eq, ite_eq_right (inner i), split, Kit.after, List.foldl_append]
    exact prefix_foldl_relay ..
  refine recursive_relay hx.weaken Poly.var.fst Poly.var.snd ?_
  rintro ⟨i, ⟨s, c⟩, u, v, split, rfl : s = _⟩
  exact (ok i).child (valid i) (gates i) (hL i) (inner i) (returned i ▸ split)

/-- An inner node makes the call on line 16 and nine more calls. -/
private theorem recursive_inner {x : ∀ i, Call (n i)} (hx : Poly Γ x) (ok : ∀ i, (x i).Ok (L i) (h i))
    (inner : ∀ i, (x i).level ≠ 0) : Recursive Γ K L h (fun i => 10 * 11 ^ ((x i).level - 1))
      fun i => (K i).after (L i) (x i) ((K i).plan (x i) ((K i).run (L i) ((x i).first (L i))).2) := by
  have hn := hK.enum
  have input := poly_input ht hL hn hh hx ok
  have levels : PolyU Γ L := funext hL ▸ un_depth (by poly) ht
  have level : PolyU Γ fun i => (x i).level := .of_le (by poly) levels fun i => (ok i).track.le
  have fine := un_fineBits (by poly) ht (ℓ := fun i => (x i).level - 1) (by poly)
    fun i => (Nat.sub_le ..).trans (hL i ▸ (ok i).track.le)
  have first :
      Recursive Γ K L h (fun i => 11 ^ ((x i).first (L i)).level) fun i => (K i).run (L i) ((x i).first (L i)) :=
    .call (by poly [Call.first]) fun i => (ok i).first (inner i)
  have both := first.bind (g := fun i y => (K i).after (L i) (x i) ((K i).plan (x i) y.2))
    (d := fun i _ => 9 * 11 ^ ((x i).level - 1))
    (recursive_after hK.weaken ht.weaken hh.weaken (fun _ => hL _) (fun _ => valid _) (fun _ => gates _) hx.weaken
      Poly.var.snd (fun _ => ok _) (fun _ => inner _) fun p => congrArg Prod.snd p.2.2.symm)
  exact both.mono fun i => by simp only [Call.first, ← one_add_mul, le_refl]

end

/-- [vMW12] Theorem 4.5: the time is `polylog (1 / ε)`. -/
theorem Kit.poly_compile {U : ∀ i, specialUnitaryGroup (n i) ℂ} (hK : Kit.Given Γ K) (ht : PolyU Γ t) (hA : Poly Γ A)
    (valid : ∀ i, (K i).Valid (mat i) (m i))
    (gates : ∀ i g, Close (2⁻¹ ^ inputBits (Fintype.card (n i)) (m i) (t i)) ((K i).gate g) (mat i g))
    (near : ∀ i, Close (2⁻¹ ^ inputBits (Fintype.card (n i)) (m i) (t i)) (A i) (U i)) :
    Poly Γ fun i => (K i).compile (t i) (A i) := by
  have hn := hK.enum
  have results := (small_output ht (fun _ => rfl) hK).prod (small_track ht (fun _ => rfl) hn)
  refine .fst (Poly.fix (f := fun i => (K i).run (depth (Fintype.card (n i)) (t i))) (fun _ x => 11 ^ x.level)
    (c := fun _ x => if x.level = 0 then 0 else 10 * 11 ^ (x.level - 1))
    (small_call ht (fun _ => rfl) hn hA.leafCount) ?values ?body (fun _ x _ => ?lighter)
    (x := fun i => ⟨depth (Fintype.card (n i)) (t i), A i, .forward, true, []⟩) (by poly) (fun i => ?root)
    (.of_le (n := fun i => 11 * (t i + 1) ^ 6) (by poly) fun _ => pow_depth_le (by norm_num) le_rfl))
  case values =>
    obtain ⟨_, bound, le⟩ := results
    exact bound.weaken.of_le fun p =>
      le _ _ ⟨⟨_, p.2.2.track.le, List.prefix_rfl⟩, _, _, p.2.2.tracked_run (valid _) (gates _) rfl⟩
  case lighter =>
    have pos : 0 < 11 ^ (x.level - 1) := by positivity
    split
    · positivity
    · calc 10 * 11 ^ (x.level - 1) < 11 ^ (x.level - 1) * 11 := by omega
        _ = 11 ^ x.level := pow_sub_one_mul ‹_› 11
  case root =>
    exact ⟨⟨⟨_, (near i).mono inv_two_pow_inputBits_le⟩, (Ht.of_leafCount _).mono (Nat.le_add_right ..)⟩,
      ⟨by simp, nofun, nofun, nofun⟩⟩
  refine Calls.congr (Calls.ite (by poly) (.pure ?leaf) ?inner) fun _ => (Kit.run_eq _).symm
  case leaf =>
    refine poly_leaf hK.weaken⁺ ht.weaken⁺ ?_ (by poly) (by poly) (by poly)
      (fun p => p.1.2.2.track.levels) (trackCap.bd ht (fun _ => rfl) hn).weaken⁺ fun p => p.1.2.2.track.ht
    exact poly_input ht.weaken⁺ (fun _ => rfl) hn.weaken⁺ hA.leafCount.weaken⁺ Poly.var.weakenSub fun p => p.1.2.2
  case inner =>
    exact recursive_inner hK.weaken⁺ ht.weaken⁺ hA.leafCount.weaken⁺ (fun _ => rfl)
      (fun _ => valid _) (fun _ => gates _) Poly.var.weakenSub (fun p => p.1.2.2) fun p => p.2

end QL.VMW12
