/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Sampler.Dual
public import QL.P01.LongCircuits.Trials
public import QL.Quantum.Built.Prepare.Regev.Uniform
public import QL.Run.Texts.Sampling
import QL.P01.Sampler.Sizes
import QL.Num.Logs.Basic
import QL.Lattice.Euclid.Sub.Primitive

/-! # Gaussian sampling given short dual vectors (Proposition 7.3)

Construction B.1 is applied to the inner product `s² ⟨·,·⟩` (Lemma 7.1(b)) and to the decoder of Proposition 6.3. -/

public section

namespace QL.Sampler

open Matrix Crypto QL.Ket QL.Regev QL.Decoder QL.Sieve

section
open Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℤ} {H : Matrix ι ι ℝ} {M : ℕ} [NeZero M]

/-- Lemma 7.2 (a) for `L = Λ/M` and `s = 1`, on the coordinates of `M z`. -/
private theorem pr_fineLaw_le {x : ℝ} (hG : Matrix.PosDef G) (hH : H.PosDef) (hx : 1 ≤ x) (hw : Width (realM G) H 1 x) :
    (fineLaw M H).prob {k | 1 / 4 ≤ quad (realM G) fun i => (k i : ℝ) / M} ≤ exp (-x) := by
  have ne : (M : ℝ)⁻¹ ≠ 0 := inv_ne_zero (NeZero.ne _)
  let b := (Pi.basisFun ℝ ι).isUnitSMul fun _ => ne.isUnit
  have coords (k : ι → ℤ) : ((b.restrictScalars ℤ).equivFun.symm k).1 = ((M : ℝ)⁻¹ • 1) *ᵥ fun i => (k i : ℝ) := by
    ext i
    simp [b, Module.Basis.isUnitSMul_apply, smul_mulVec, Pi.single_apply, mul_comm]
  have tail := lem_width_ball hG hH ((isQuot_iff hH).2 rfl) one_pos hx
    ((width_iff (posDef_realM hG) hH (by linarith)).1 hw) (.span ℤ (Set.range b))
  rw [pr_lattice_eq hH one_pos (e := (b.restrictScalars ℤ).equivFun.symm.toEquiv)
    ((isUnit_iff_isUnit_det _).2 (by simp [NeZero.ne])) coords fun z => 1 / 4 ≤ quad (realM G) z] at tail
  have form : (4 : ℝ) • (((M : ℝ)⁻¹ • 1)ᵀ * ((1 : ℝ) ^ 2 • H) * ((M : ℝ)⁻¹ • 1)) = (4 / (M : ℝ) ^ 2) • H := by
    simp only [transpose_smul, transpose_one, Matrix.mul_smul, smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]
    congr 1
    ring
  rw [form] at tail
  simpa only [fineLaw, smul_mulVec, one_mulVec, div_eq_inv_mul (_ : ℝ) M, Pi.smul_def, smul_eq_mul] using tail

/-- Proposition 7.3, proof: the hypotheses of Proposition B.2 hold, and `2 δ_𝒞 + 3 δ_Λ ≤ ε²/4`, if `𝒞` returns each `z`
with `b(z, z) < 1/4` from its coset with probability at least `1 - δ`, `δ = ε²/2⁴`. -/
theorem errors_le {ε : ℝ} {X : Type} {pt : X → ι → ℤ} {K : (ι → ZMod M) → PMF (Option X)} (hG : Matrix.PosDef G)
    (hH : H.PosDef) (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) (hw : Width (realM G) H 1 (2 * log (8 / ε)))
    (hd : ∀ k : ι → ℤ, quad (ratM G) (fun i => (k i : ℚ) / M) < 1 / 4 → 1 - ε ^ 2 / 2 ^ 4 ≤ success pt K k) :
    formMass H 0 - 1 ≤ 1 / 3 ∧ miss pt K H ≤ 1 / 2 ∧ 2 * miss pt K H + 3 * (formMass H 0 - 1) ≤ ε ^ 2 / 4 := by
  set δ := ε ^ 2 / 2 ^ 4 with hδ
  set x := 2 * log (8 / ε) with hx
  have one_le : 1 ≤ x := by
    have := log_le_log (by norm_num) (show 2 ≤ 8 / ε by rw [le_div_iff₀ h0]; linarith)
    linarith [log_two_gt_d9]
  have exp_eq : exp (-x) = ε ^ 2 / 64 := by
    rw [exp_neg, hx, mul_comm, exp_mul, exp_log (by positivity), rpow_two]
    field
  have found (k : ι → ℤ) (short : quad (realM G) (fun i => (k i : ℝ) / M) < 1 / 4) : 1 - δ ≤ success pt K k := by
    refine hd k ?_
    rw [← Rat.cast_lt (K := ℝ), ← Rat.coe_castHom, ← quad_map]
    convert short using 2
    · ext; simp
    · ext; simp
    · norm_num
  have miss_le : miss pt K H ≤ δ + exp (-x) :=
    (tsum_miss_le _ (fun _ => PMF.pr_nonneg ..) (by positivity) fun k hk => found k (not_le.1 hk)).trans
      (add_le_add_right (pr_fineLaw_le hG hH one_le hw) _)
  have mass_le : formMass H 0 - 1 ≤ 2 * exp (-x) := by simpa using hw.mass hG hH one_pos one_le
  have errors_eq : 2 * δ + 8 * exp (-x) = ε ^ 2 / 4 := by rw [exp_eq]; ring
  have le_sixteenth : ε ^ 2 / 4 ≤ 1 / 16 := by nlinarith
  have : 0 < exp (-x) := exp_pos _
  have : 0 < δ := by positivity
  exact ⟨by linarith, by linarith, by linarith only [miss_le, mass_le, errors_eq]⟩

end

namespace Draw

variable (q : Draw) (β : ℕ)

/-- The output of a decoder on the coset `t` is the error with probability at least `1 - ε²/2⁴`. -/
@[expose] def Finds (t : Words q.m (q.step β).log) (μ : PMF (Option (Fin q.m → ℚ))) : Prop :=
  ∀ z, IsError q.G ((q.step β).target t) z → 1 - ((q.ε ^ 2 / 2 ^ 4 : ℚ) : ℝ) ≤ μ.real (some z)

theorem fits_val (y : Words q.m (q.step β).outWidth) : q.Fits β y.val := y.abs_val_le

private theorem succ_mul_enum_le {m : ℕ} {α : Type} [Enc α] (A : Matrix (Fin m) (Fin m) α) :
    (m + 1) * leafCount (Enumeration.list : List (Fin m)) ≤ leafCount A := by
  have rows := List.length_nsmul_le_sum ((Enumeration.list : List (Fin m)).map fun j => leafCount (A j)) _
    (List.forall_mem_map.2 fun j _ => leafCount_enum_le (A j))
  rw [List.length_map, show (Enumeration.list : List (Fin m)).length = m from Enumeration.card_fin m,
    smul_eq_mul] at rows
  rw [add_one_mul, add_comm]
  exact (Nat.add_le_add_left rows _).trans (leafCount_fun (δ := fun _ => Fin m → α) A).ge

private theorem lt_leafCount_enum (m : ℕ) : m < leafCount (Enumeration.list : List (Fin m)) :=
  (Enumeration.card_fin m).ge.trans_lt (length_lt_leafCount _)

private theorem leafCount_parts : leafCount q = leafCount (UnaryNumber.mk q.m) +
    (leafCount q.G + (leafCount q.H + (leafCount q.X + (leafCount q.c + (leafCount q.sSq + leafCount q.ε))))) := rfl

private theorem indices_le : 3 * ((q.m + 1) * leafCount (Enumeration.list : List (Fin q.m))) ≤ leafCount q := by
  have := succ_mul_enum_le q.G
  have := succ_mul_enum_le q.H
  have := succ_mul_enum_le q.X
  have := q.leafCount_parts
  omega

theorem two_mul_le : 2 * q.m ≤ leafCount q := by
  nlinarith [q.indices_le, lt_leafCount_enum q.m]

theorem rank_le : q.m ≤ leafCount q := (Nat.le_mul_of_pos_left _ two_pos).trans q.two_mul_le

theorem le_leafCount (pos : 1 ≤ q.m) : 14 ≤ leafCount q := by
  have rank : leafCount (UnaryNumber.mk q.m) = q.m + 1 := by simp [leafCount]
  have indices : 4 ≤ (q.m + 1) * leafCount (Enumeration.list : List (Fin q.m)) := by nlinarith [lt_leafCount_enum q.m]
  linarith [succ_mul_enum_le q.G, succ_mul_enum_le q.H, succ_mul_enum_le q.X, q.leafCount_parts]

theorem leafCount_data_le : leafCount q.data ≤ leafCount q ∧ leafCount q.ε < leafCount q := by
  have parts :
      leafCount q.data = leafCount q.G + (leafCount q.H + (leafCount q.X + (leafCount q.c + leafCount q.sSq))) := rfl
  have := q.leafCount_parts
  have : 0 < leafCount q.G := BinaryTree.size_pos _
  omega

variable {q β}

private theorem le_cube {m E n : ℕ} (lt : m < E) (indices : 3 * ((m + 1) * E) ≤ n) :
    E + m * (6 * ((4 * m ^ 2 + 1) * n) + 17) ≤ (n + 2) ^ 3 := by logs

private theorem Fits.leafCount_le_rank {y} (h : q.Fits β y) :
    leafCount y ≤ leafCount (Enumeration.list : List (Fin q.m)) + q.m * (6 * ((4 * q.m ^ 2 + 1) * β) + 17) := by
  have width : (q.step β).outWidth ≤ 3 * gramBits q.m β + 6 := (q.step β).outWidth_le
  refine (leafCount_fun_le y fun i => leafCount_int_le_of_le (h i)).trans ?_
  rw [Enumeration.card_fin]
  rw [gramBits] at width
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

/-- Proposition 7.3: the integers have polynomially many bits. -/
theorem Fits.leafCount_le {y} (h : q.Fits β y) (bits : leafCount q ≤ β) : leafCount y ≤ (β + 2) ^ 3 :=
  h.leafCount_le_rank.trans (le_cube (lt_leafCount_enum q.m) (q.indices_le.trans bits))

/-- Proposition 7.3, proof: the data of Construction B.1 have polynomially many bits. -/
theorem len_le (bits : leafCount q ≤ β) : leafCount (q.gram, q.c, q.ε) ≤ gramBits q.m β := by
  have parts := q.leafCount_parts
  have entry (i j) : leafCount (q.gram i j) ≤ 4 * β := by
    have := leafCount_rat_mul_lt q.sSq (q.H i j)
    have := leafCount_entry_le q.H i j
    have := (enc (UnaryNumber.mk q.m)).size_pos
    change leafCount (q.sSq * q.H i j) ≤ _
    unfold leafCount at *
    omega
  have gram := leafCount_matrix_le_of_le entry
  have indices := succ_mul_enum_le q.H
  rw [Enumeration.card_fin] at gram
  rw [gramBits]
  change leafCount q.gram + (leafCount q.c + leafCount q.ε) ≤ _
  nlinarith

variable (h : q.Valid) (bits : leafCount q ≤ β)
include h bits

theorem Valid.step : (q.step β).Valid :=
  ⟨⟨h.posDef.smul h.sSq_pos, h.eps_pos, h.eps_le, len_le bits⟩, h.pos⟩

/-- Proposition 7.3, proof: the inputs of the decoder have polynomially many bits. -/
theorem Valid.input (t : Words q.m (q.step β).log) : Input (decBits q.m β q.ε) q.G q.X ((q.step β).target t) :=
  have pair : leafCount (q.G, q.X) ≤ β := by
    have := q.leafCount_parts
    change leafCount q.G + leafCount q.X ≤ β
    omega
  ⟨h.pos, le_add_right (q.step β).le_decBits, le_add_right ((q.step β).toSize.bitlen_target_le pair t), h.form, h.short⟩

omit bits in
/-- By 7.1 (b) we may assume that `s = 1`. -/
private theorem Valid.width_gram : Width (realM q.G) (q.step β).gramR 1 (2 * Real.log (8 / q.ε)) := by
  have hs : (0 : ℝ) < q.sSq := Rat.cast_pos.2 h.sSq_pos
  convert h.width.scale (Matrix.posDef_map_ratCast_iff.2 h.posDef) (Real.sqrt_pos.2 hs) using 1
  ext
  simp [gram, hs.le]

/-- The errors in Construction B.1 with such a decoder. -/
theorem Valid.rare (D : Words q.m (q.step β).log → PMF (Option (Fin q.m → ℚ))) (hD : ∀ t, q.Finds β t (D t)) :
    (q.step β).Rare fun t => (D t).map (Option.map (q.step β).scale) := by
  have pos : (0 : ℝ) < q.ε := Rat.cast_pos.2 h.eps_pos
  obtain ⟨mass, miss, sum⟩ := Sampler.errors_le (M := 2 ^ (q.step β).log) (pt := Words.val)
    (K := fun t => (D t).map (Option.map (q.step β).scale)) h.form (h.step bits).posDef_gramR pos
    (h.step bits).sizes.eps_le h.width_gram fun k hk => by
      have hz : IsError q.G ((q.step β).target (residueOf _ k)) fun i => (k i : ℚ) / 2 ^ (q.step β).log :=
        ⟨⟨_, (q.step β).div_eq_target_add k⟩, by simpa using hk⟩
      refine le_trans (by simp) ((hD _ _ hz).trans ((q.step β).le_success D fun i => ?_))
      have form : leafCount q.G ≤ β := le_trans (by have := q.leafCount_parts; omega) bits
      refine (abs_coord_lt h.form (hz.2.le.trans (by norm_num)) i).trans_le (pow_le_pow_right₀ one_le_two ?_)
      simp only [Step.errBits, ← add_assoc]
      gcongr
  exact ⟨miss, mass, sum⟩

end Draw

private theorem le_fourth {m E β n : ℕ} (pos : 1 ≤ m) (lt : m < E) (hn : (2 * m + 3) * E ≤ n)
    (hβ : β ≤ (4 * m + 16) * n) : E + m * (6 * ((4 * m ^ 2 + 1) * β) + 17) ≤ n ^ 4 := by
  have base : (2 * m + 3) * (m + 1) ≤ n := le_trans (by gcongr; omega) hn
  have factor : 1 + m * (6 * ((4 * m ^ 2 + 1) * (4 * m + 16)) + 17) ≤ ((2 * m + 3) * (m + 1)) ^ 3 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' pos
    ring_nf
    omega
  have E_le : E ≤ n := le_trans (by nlinarith) hn
  calc _ ≤ n + m * (6 * ((4 * m ^ 2 + 1) * ((4 * m + 16) * n)) + 17 * n) := by gcongr; omega
    _ = (1 + m * (6 * ((4 * m ^ 2 + 1) * (4 * m + 16)) + 17)) * n := by ring
    _ ≤ n ^ 3 * n := by gcongr; exact factor.trans (Nat.pow_le_pow_left base 3)

variable {I : SamplingInstance}

theorem sampAns_of_rank_zero (hD : I.D = 0) (y : Fin I.D → ℤ) : sampAns 4 I y := by
  have indices := leafCount_fun_le (b := 0) y fun i => (i.cast hD).elim0
  have := leafCount_instance (I := I)
  have := leafCount_enum_le I.c
  exact le_trans (by omega) (Nat.le_self_pow four_ne_zero _)

/-- Lemma 9.6 (c): the bit length of the input of `𝒜₁` is polynomial in that of the instance. -/
private theorem leafCount_instDraw_le (hI : I.Valid) (pos : 1 ≤ I.D) {X} (hX : IsShortDual I.b X ((12 * I.D) ^ 2)) :
    leafCount (instDraw I X) ≤ (4 * I.D + 16) * leafCount I := by
  have gram : leafCount (instDraw I X).H = leafCount I.S := congrArg leafCount (mul_S hI)
  have center : leafCount (instDraw I X).c = leafCount I.c := congrArg leafCount (mulVec_c hI)
  have numbers : leafCount (instDraw I X).sSq + leafCount (instDraw I X).ε ≤ 20 := by
    change leafCount (1 : ℚ) + leafCount I.eps ≤ 20
    unfold SamplingInstance.eps
    split_ifs <;> decide +kernel
  have rank : leafCount (UnaryNumber.mk (instDraw I X).m) = I.D + 1 := by simp [leafCount, instDraw, gaussDraw]
  have dual := leafCount_short_le (isForm_of_valid hI) hX
  have whole := (instDraw I X).leafCount_parts
  have parts := leafCount_instance (I := I)
  have indices := (Nat.mul_le_mul_left (I.D + 1) (Draw.lt_leafCount_enum I.D)).trans (Draw.succ_mul_enum_le I.S)
  change _ = _ + (leafCount I.b + (_ + (leafCount X + _))) at whole
  nlinarith

/-- Lemma 9.6 (c): the answers of `𝒜₁` have at most `β' ^ 4` bits. -/
theorem sampAns_of_fits (hI : I.Valid) (pos : 1 ≤ I.D) {X} (hX : IsShortDual I.b X ((12 * I.D) ^ 2)) {y}
    (h : (instDraw I X).Fits (leafCount (instDraw I X)) y) : sampAns 4 I y := by
  have indices : (2 * I.D + 3) * leafCount (Enumeration.list : List (Fin I.D)) ≤ leafCount I := by
    linarith [Draw.succ_mul_enum_le I.b, Draw.succ_mul_enum_le I.S, leafCount_enum_le I.c, leafCount_instance (I := I)]
  exact h.leafCount_le_rank.trans (le_fourth pos (Draw.lt_leafCount_enum I.D) indices (leafCount_instDraw_le hI pos hX))

theorem Draw.poly_data {Γ : Ctx} {q : Γ.ι → Draw} (h : Poly Γ q) : Poly Γ fun i => (q i).data := by poly

variable {Γ : Ctx} {m β : Γ.ι → ℕ} {ε : Γ.ι → ℚ} (hm : PolyU Γ m) (hβ : PolyU Γ β) (hε : Poly Γ ε)
include hm hβ

theorem un_gramBits : PolyU Γ fun i => gramBits (m i) (β i) := by poly [gramBits]

include hε

/-- Proposition 7.3, proof: the numbers of Construction B.1 have polynomially many bits, so that `lg M ≤ poly(β)`
(`Size.Polys.log`). -/
theorem polys_drawSize : Size.Polys Γ fun i => drawSize (m i) (β i) (ε i) := by poly [un_gramBits, Size.Polys.of_bits]

theorem un_decBits : PolyU Γ fun i => decBits (m i) (β i) (ε i) :=
  ((polys_drawSize hm hβ hε).un_decBits hβ).un_add
    ((hε.rat_pow (.const (UnaryNumber.mk 2))).rat_div (.const _)).un_leafCount

end QL.Sampler
