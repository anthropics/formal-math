/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Dense.Query
import QL.Quantum.Built.Prepare.Regev.Uniform
import QL.Quantum.Listing.Trusted.Block
import QL.Quantum.Built.OneCircuit.Branch
import QL.Quantum.Long.Closings.Tabled
import QL.Gauss.Form.Ball
import Batteries.Data.BitVec.Lemmas
import QL.P01.Decode.Lattice.VJ
import QL.Data.Arith.Digits
import QL.Quantum.Listing.Trusted.Given
public import QL.P01.Zero.Trusted.Self
import QL.Quantum.Staged.Long.LAlong
import QL.Quantum.Staged.Long.Run
import QL.Quantum.Staged.Long.StreamSolve
public import QL.Quantum.Staged.Carrying.Stream
public import QL.Quantum.Built.Prepare.Regev.Step
import QL.LinAlg.Form.Rational
import QL.LinAlg.Matrix.Inverse
public import QL.P01.Data.Input.Euclid

/-! # Discrete Gaussian sampling (Theorem B (d), Section 13.2) -/

public section

namespace QL

open Alg Common Euclid Machine Matrix Regev
open scoped ENNReal

namespace DgsQuery

variable (x : DgsQuery) (β : ℕ) (stop : ∀ x : FiltQuery, Alg runSig (trySig.Answer x))

/-- The decoder as a quantum algorithm. -/
@[expose]
noncomputable def quantumDecoder (t : Words x.r (x.step β).log) :
    Alg runSig (Option (Words x.r (x.step β).errWidth)) := (x.scaled β t).subst stop

/-- The output of the decoder, read off the bits of the output register. -/
@[expose] noncomputable def output {r w : ℕ} (l : List Bool) : Option (Words r w) :=
  if l.headD false then some (dec (BinaryTree.parse l.tail)) else none

/-- The program of `s` carries out the decoder on inputs of `κ` words within `T` steps and writes at most `κ` bits;
`𝒞` is the member for these numbers of a family `D` of circuits as in Lemma 13.1. -/
structure Implements (s : Long.Source) (D : CircuitSizes → Common.QuantumCircuit) (κ T : ℕ) (𝒞 : Common.QuantumCircuit)
    (levels : Set ℕ := .univ) : Prop where
  simulates : Simulates s.prog D
  circuit : 𝒞 = D ([⟨κ⟩], ⟨64 * κ⟩, ⟨T⟩, ⟨κ⟩)
  input_fits : ∀ t : Words x.r (x.step β).log, bitSize (x.further, UnaryNumber.mk β, t) ≤ 64 * κ
  output_fits : ∀ y : Words x.r (x.step β).errWidth, bitSize y < κ
  executes : ∀ t, Long.Runs s κ (enc (x.further, UnaryNumber.mk β, t)) (x.quantumDecoder β stop t) T levels

variable (κ : ℕ) (𝒞 : Common.QuantumCircuit)

/-- The distribution of the output of `𝒞` on the coset `t`. -/
@[expose] noncomputable def kernel : (x.step β).Kernel := fun t =>
  (𝒞.law fun i => (input β κ x.further t).getLsbD i).map fun v => output (.ofFn v)

variable {x β stop κ 𝒞}

theorem reads_output {r w : ℕ} : Reads (output (r := r) (w := w)) := by
  refine ⟨?_, fun l zero => ite_eq_right (Bool.eq_false_iff.1 zero)⟩
  rintro _ y ⟨_, rfl⟩
  simp [output, bitsOf_eq, BinaryTree.parse_prefixCode_append, dec_enc]

theorem Implements.wf {s D T levels} (h : x.Implements β stop s D κ T 𝒞 levels) : 𝒞.WellFormed :=
  h.circuit ▸ (h.simulates [κ] ..).1

theorem Implements.haltsOn {s D T levels} (h : x.Implements β stop s D κ T 𝒞 levels)
    (t : Words x.r (x.step β).log) :
    HaltsOn s.prog [κ] (Crypto.toWords (input β κ x.further t)) T :=
  have ⟨length, begins⟩ := begins_word (x := enc (x.further, UnaryNumber.mk β, t)) (h.input_fits t)
  ((h.executes t).halts _ length begins).2

/-- By Lemma 13.1 the circuit misses a good output with at most the probability with which the decoder does. -/
theorem Implements.le_pr {s D T levels} (h : x.Implements β stop s D κ T 𝒞 levels) {t}
    {good : Words x.r (x.step β).errWidth → Prop} {δ : ℝ} (hδ : 0 ≤ δ)
    (miss : ((x.quantumDecoder β stop t).prob runLaws fun o => ¬∃ y, o = some y ∧ good y) ≤ .ofReal δ) :
    1 - δ ≤ (x.kernel β κ 𝒞 t).prob {o | ∃ y, o = some y ∧ good y} := by
  obtain ⟨length, begins⟩ := begins_word (x := enc (x.further, UnaryNumber.mk β, t)) (h.input_fits t)
  have program := (h.executes t).le_says length begins (fun y _ _ => h.output_fits y) hδ miss
  have circuit := h.simulates.pr_law (ps := [κ]) h.circuit (h.haltsOn t).endsWithin
    fun l => ∃ y, good y ∧ true :: bitsOf y <+: l
  refine (program.trans circuit.ge).trans ?_
  rw [kernel, PMF.pr_map]
  exact PMF.pr_mono _ fun v ⟨y, good_y, written⟩ => ⟨y, reads_output.1 _ y written, good_y⟩

private theorem leafCount_parts : leafCount x =
    leafCount x.n +
      (leafCount x.r + (leafCount x.q.G + leafCount x.q.Z + (leafCount x.c + (leafCount x.ε + leafCount x.sq)))) := rfl

private theorem leafCount_data_le (x : DgsQuery) : leafCount (x.q, x.c, x.sq) ≤ leafCount x := by
  change leafCount x.q.G + leafCount x.q.Z + (leafCount x.c + leafCount x.sq) ≤ _
  rw [leafCount_parts]
  omega

/-- The data of Construction B.1 have polynomially many bits. -/
private theorem bitlen_step_le (bits : leafCount x ≤ β) : leafCount (x.sq • x.q.G⁻¹, x.c, x.ε) ≤ gramBits x.r β := by
  have parts := leafCount_parts (x := x)
  have long : 1 ≤ β := (BinaryTree.size_pos _).trans_le bits
  have height : Ht (4 * β) (x.sq • x.q.G⁻¹) := ((Ht.inv_of_leafCount _).smul x.sq).mono (by omega)
  have gram := leafCount_matrix_le_of_le fun i j => leafCount_rat_le_of_le (height.den_le i j) (height.abs_le i j)
  have indices := (leafCount_matrix x.q.G).ge.trans' (Nat.add_le_add_left (Nat.le_add_right ..) _)
  rw [Enumeration.card_fin] at gram indices
  rw [gramBits]
  change leafCount (x.sq • x.q.G⁻¹) + (leafCount x.c + leafCount x.ε) ≤ _
  nlinarith [Nat.mul_le_mul_left (x.r * x.r) (show 4 * (4 * β) + 2 * (4 * β) + 8 ≤ 32 * β by omega)]

private theorem gramR_step : (x.step β).gramR = (x.sq : ℝ) • x.q.G⁻¹.map (↑) := by
  ext
  simp [Given.dual]

private theorem quad_gramB (z : Fin x.r → ℤ) :
    (quad (x.q.G⁻¹.map (↑)) fun i => (z i : ℝ)) = (quad x.q.G⁻¹ fun i => (z i : ℚ) : ℚ) :=
  (congrArg (quad _) (castVec_intCast (Rat.castHom ℝ) z)).symm.trans (quad_map (Rat.castHom ℝ) x.q.G⁻¹ (ratV z))

variable (hx : x.Valid)
include hx

@[sign] private theorem Valid.rank_pos : 1 ≤ x.r := hx.valid.one_le hx.pos

private theorem Valid.dual : x.q.dual.Valid x.n x.k :=
  have h := hx.valid.realizes; have ⟨_, h'⟩ := h.dual; h'.valid (h.isModLat hx.valid).dual

@[sign] private theorem Valid.miss_pos : 0 < missBound x.ε := by
  unfold missBound
  positivity

private theorem Valid.miss_le_eps : (missBound x.ε : ℝ) ≤ 1 / 2 ^ 10 := by
  have : missBound x.ε ≤ 1 / 2 ^ 10 := by
    have := hx.eps_pos
    have := hx.eps_le
    unfold missBound
    nlinarith
  simpa using Rat.cast_le (K := ℝ).2 this

private theorem Valid.one_le_log : 1 ≤ Real.log (2 / missBound x.ε) := by
  have h0 : (0 : ℝ) < missBound x.ε := mod_cast hx.miss_pos
  rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ h0]
  nlinarith [hx.miss_le_eps, Real.exp_one_lt_d9]

private theorem Valid.exp_neg_log : Real.exp (-Real.log (2 / missBound x.ε)) = missBound x.ε / 2 := by
  rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-- Step 1: the number `λ₀` satisfies (13.2). -/
private theorem Valid.lam_spec [lam0Task.Method] : lam0Task.IsSolution (x.r, x.ε, x.sq) x.lam :=
  Common.Search.Method.spec (A := lam0Task) (x.r, x.ε, x.sq) ⟨hx.rank_pos, hx.eps_pos, hx.eps_le, hx.sq_pos⟩

private theorem Valid.le_lam [lam0Task.Method] :
    √x.r + √(2 * Real.log (2 / missBound x.ε)) ≤ √(2 * Real.pi) * √x.sq * √x.lam := hx.lam_spec.1

private theorem Valid.lam_pos [lam0Task.Method] : 0 < x.lam := by
  have h := hx.le_lam
  by_contra h0
  rw [Real.sqrt_eq_zero_of_nonpos (x := x.lam) (mod_cast not_lt.1 h0), mul_zero] at h
  exact h.not_gt (by positivity)

private theorem Valid.sq_radius [lam0Task.Method] : (√x.lam / 2) ^ 2 = (x.lam / 4 : ℚ) := by
  rw [div_pow, Real.sq_sqrt (mod_cast hx.lam_pos.le)]
  norm_num

theorem Valid.step (bits : leafCount x ≤ β) : (x.step β).Valid :=
  ⟨⟨hx.valid.posDef.inv.smul hx.sq_pos, hx.eps_pos, hx.eps_le, bitlen_step_le bits⟩, hx.rank_pos⟩

/-- First paragraph, in coordinates: a point `y` of the dual lattice `ς⁻² M` of `Λ` with respect to `S` is held by the
integers `S(y, e_i)`, the coordinates of `ς² y`, and `S(y, y) = ς⁻² ‖ς² y‖²`. -/
private theorem Valid.inv_gramR_step : (x.step β).gramR⁻¹ = (x.sq : ℝ)⁻¹ • x.q.G.map (↑) := by
  rw [gramR_step, Matrix.inv_smul_of_ne (mod_cast hx.sq_pos.ne'), ← Rat.coe_castHom, Matrix.inv_map_ringHom,
    nonsing_inv_nonsing_inv _ hx.valid.posDef.isUnit_det]

/-- First paragraph: `y ↦ ς² y` transforms the discrete Gaussian on the dual lattice of `Λ` with respect to `S` into
`D_{M,ς,c}`; without coordinates this is `map_gaussLaw_dilate`. -/
theorem Valid.law_step : (x.step β).law = x.law := by
  rw [Step.law, dualLaw, hx.inv_gramR_step]
  rfl

/-- First paragraph: `nd_min(Λ) = 1/nd_max(M)` for `Λ = M*`, in coordinates. -/
theorem Valid.ndMin_dual :
    extendedMinNormalizedDet x.q.dual.lat = (ENNReal.ofReal (determinantSmoothing x.q.lat))⁻¹ := by
  have realizes := hx.dual.realizes
  have isLat := (realizes.isModLat hx.dual).isLat
  obtain ⟨_, again⟩ := realizes.dual
  have dual_dual : x.q.dual.dual.lat = x.q.lat :=
    congrArg (fun G => latOf (vecsOf G) ⊤) (nonsing_inv_nonsing_inv _ hx.valid.posDef.isUnit_det)
  rw [← dual_dual, again.ndMax_lat, ← (inv_le_ndMin_dual isLat.isLat_dual le_rfl).1, isLat.dual_dual]

/-- Step 1, the third inequality of the first display, divided by `(2π)^(1/2) ς`: the hypothesis on `ς`. -/
private theorem Valid.room_le_ndMin :
    .ofReal ((√x.r + √(14 * Real.log (2 / x.ε))) / (√(2 * Real.pi) * √x.sq)) ≤
      extendedMinNormalizedDet x.q.dual.lat := by
  have width_pos : (0 : ℝ) < √x.sq := Real.sqrt_pos.2 (mod_cast hx.sq_pos)
  have wide := ENNReal.ofReal_le_ofReal hx.wide
  rwa [ENNReal.ofReal_mul' (etaDet_nonneg _), ← inv_inv (ENNReal.ofReal (determinantSmoothing _)), ← hx.ndMin_dual,
    ← div_eq_mul_inv,
    ENNReal.div_le_iff_le_mul (.inr ENNReal.ofReal_ne_top) (.inr (by simpa using width_pos)), mul_comm,
    ← ENNReal.div_le_iff_le_mul (.inl (by simpa using width_pos)) (.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_div_of_pos width_pos, minWidth, div_div] at wide

/-- Step 1: `λ₀ < nd_min(Λ)`, as `1 + u < 1 + 3u`. -/
theorem Valid.lam_lt : .ofReal √x.lam < extendedMinNormalizedDet x.q.dual.lat := by
  refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.sqrt_nonneg _)).2 ?_) hx.room_le_ndMin
  have u_pos : 0 < 1 / (33 * √x.r) := by positivity
  rw [lt_div_iff₀' (by positivity)]
  calc √(2 * Real.pi) * √x.sq * √x.lam
      ≤ (1 + 1 / (33 * √x.r)) * (√x.r + √(2 * Real.log (2 / missBound x.ε))) := hx.lam_spec.2
    _ < (1 + 3 * (1 / (33 * √x.r))) * (√x.r + √(2 * Real.log (2 / missBound x.ε))) := by gcongr; linarith
    _ ≤ √x.r + √(14 * Real.log (2 / x.ε)) := radius_room hx.rank_pos hx.eps_pos hx.eps_le

private theorem Valid.dual_ne_bot : x.q.dual.lat ≠ ⊥ :=
  have h := hx.dual.realizes
  (h.isLat ⊤).rk_eq_zero_iff.not.1 (by have := hx.rank_pos; rw [h.rk_latOf]; simp; omega)

/-- Step 1: `λ₀ < nd_min(Λ) ≤ λ₁(Λ)`, by Corollary 11.4 (c). -/
private theorem Valid.lam_lt_succMin : √x.lam < Euclid.successiveMinimum x.q.dual.lat 1 := by
  have h : IsDiscreteLattice x.q.dual.lat := hx.dual.realizes.isLat ⊤
  refine lt_of_lt_of_le ?_ (ndj_le_lam h le_rfl (Nat.pos_of_ne_zero (h.rk_eq_zero_iff.not.2 hx.dual_ne_bot)))
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.sqrt_nonneg _)).1
    (hx.lam_lt.trans_eq (h.ndj_one hx.dual_ne_bot).symm)

/-- Step 2: the decoder is that of Corollary 11.15 for `Λ` and `ϱ = λ₀/2`. -/
theorem Valid.decodeData [lam0Task.Method] :
    ∃ w l, DecodeData x.n x.k x.q.dual (vecsOf x.q.dual.G) x.q.dual.lat x.q.dual.zeta 1 (√x.lam / 2) w l (x.lam / 4) :=
  ⟨_, _, hx.dual.realizes.decodeData (hx.dual.realizes.isModLat hx.dual) le_rfl
    (half_pos (Real.sqrt_pos.2 (mod_cast hx.lam_pos))) hx.sq_radius⟩

theorem Valid.decoder_asks [lam0Task.Method] {l} (t) :
    (x.decoder (l := l) t).Asks tryAns fun y => y.Valid ∧ y.n = x.n ∧ y.k = x.k + 1 :=
  have ⟨_, _, H⟩ := hx.decodeData
  .bind .step fun _ _ => (tryBdd_asks H).bind fun _ _ => .step

omit hx in
/-- Step 2: the decoder makes its query in rank `k + 1`. -/
theorem Within.decoder_asks [lam0Task.Method] {n k : ℕ} (h : x.Within n k) {l} (t) :
    (x.decoder (l := l) t).Asks tryAns (FiltQuery.Within n (k + 1)) :=
  (h.1.decoder_asks t).mono fun _ ⟨v, e, e'⟩ => ⟨v, by omega, e.trans_le h.2.1, e'.trans_le (Nat.succ_le_succ h.2.2)⟩

private theorem Valid.posDef_gramB : (x.q.G⁻¹.map (↑) : Matrix _ _ ℝ).PosDef :=
  Matrix.posDef_map_ratCast_iff.2 hx.valid.posDef.inv

/-- Step 3: `Tr(S⁻¹ b) = r/ς²` and `‖S⁻¹ b‖ = 1/ς²`, as `b = ς⁻² S`; in the basis `(a e_i)`, `a² = c`. -/
private theorem Valid.trace_norm {c : ℝ} (hc : 0 < c) :
    ((c • (x.step β).gramR)⁻¹ * (c • x.q.G⁻¹.map ((↑) : ℚ → ℝ))).trace = (x.r : ℝ) / x.sq ∧
      (1 / x.sq : ℝ) • c • (x.step β).gramR - c • x.q.G⁻¹.map (↑) = 0 := by
  have hs : (x.sq : ℝ) ≠ 0 := mod_cast hx.sq_pos.ne'
  rw [gramR_step, smul_smul, smul_smul, Matrix.inv_smul_of_ne (mul_ne_zero hc.ne' hs), Matrix.smul_mul, Matrix.mul_smul,
    nonsing_inv_mul _ hx.posDef_gramB.isUnit_det, smul_smul, trace_smul, trace_one, Fintype.card_fin,
    smul_eq_mul, ← sub_smul]
  exact ⟨by field_simp, by rw [show _ - c = 0 by field_simp; ring, zero_smul]⟩

/-- Step 3: the first inequality of (13.2) is the hypothesis of Lemma A.5. -/
private theorem Valid.conc_hyp :
    √(x.r / x.sq) + √(2 * Real.log (2 / missBound x.ε) * (1 / x.sq)) ≤ √(2 * Real.pi) * √x.lam := by
  have hs : (0 : ℝ) < x.sq := mod_cast hx.sq_pos
  rw [mul_one_div, Real.sqrt_div' _ hs.le, Real.sqrt_div' _ hs.le, ← add_div, div_le_iff₀ (Real.sqrt_pos.2 hs),
    mul_right_comm]
  exact hx.le_lam

/-- `λ₀ ≤ λ₁(Λ)`, in coordinates. -/
private theorem Valid.lam_le {z : Fin x.r → ℤ} (hz : z ≠ 0) : x.lam ≤ quad x.q.G⁻¹ fun i => (z i : ℚ) := by
  have h := hx.dual.realizes
  have := hx.lam_lt_succMin.le.trans ((isLeast_lam_one (h.isLat ⊤) hx.dual_ne_bot).2
    ⟨latticePoint _ z, ⟨⟨z, trivial, rfl⟩, (map_eq_zero_iff _ h.latticePoint_injective).not.2 hz⟩, rfl⟩)
  rw [Real.sqrt_le_left (norm_nonneg _), ← pt_intCast, h.norm_pt_sq] at this
  exact_mod_cast this

private theorem Valid.decoder_ok {l} (t) : (x.decoder (l := l) t).Asks tryAns fun y => y.Valid ∧ 1 ≤ y.k :=
  (hx.decoder_asks t).mono fun _ h => ⟨h.1, h.2.2 ▸ Nat.le_add_left ..⟩

theorem Valid.scaled_ok (t) : (x.scaled β t).Asks tryAns fun y => y.Valid ∧ 1 ≤ y.k :=
  (hx.decoder_ok _).bind fun _ _ => .pure

/-- Step 2: `⌈lg (1/δ)⌉` executions all return «failure» with probability at most `δ`. -/
private theorem Valid.pow_execs_le : (1 / 2 : ℝ≥0∞) ^ x.execs ≤ .ofReal (missBound x.ε) := by
  have inv_le : 1 / missBound x.ε ≤ 2 ^ x.execs := (Nat.le_ceil _).trans (mod_cast Nat.le_pow_clog one_lt_two _)
  rw [one_div_le hx.miss_pos (by positivity), ← Rat.cast_le (K := ℝ)] at inv_le
  exact le_of_eq_of_le (by simp [ENNReal.ofReal_inv_of_pos, ENNReal.inv_pow]) (ENNReal.ofReal_le_ofReal inv_le)

/-- Step 2: as `2ϱ = λ₀ < nd_min(Λ)`, the list for the coset of a point `z = y / 2ˡ` with `‖z‖ ≤ λ₀/2` has the one
element `p = t - z`, unless all executions have returned «failure». -/
private theorem Valid.sure_list {y : Fin x.r → ℤ}
    (hy : (quad x.q.G⁻¹ fun i => (y i : ℚ) / 2 ^ (x.step β).log) ≤ x.lam / 4) :
    (tryBdd x.execs x.n x.q.dual ((x.step β).target (Lwe.residueOf _ y)) (x.lam / 4)).Sure tryAns fun o =>
      ∀ l ∈ o, l = [-fun i => y i / (2 ^ (x.step β).log : ℕ)] := by
  obtain ⟨_, _, data⟩ := hx.decodeData
  intro o ho l hl
  obtain ⟨⟨-, near⟩, at_most_one⟩ := tryBdd_sure data
    (by rw [mul_div_cancel₀ _ two_ne_zero]; exact hx.lam_lt) o ho l hl
  have mem := (near (-fun i => y i / (2 ^ (x.step β).log : ℕ))).2 <| by
    rw [map_neg, sub_neg_eq_add, ← pt_intCast, ← map_add, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
      data.norm_pt_sq, hx.sq_radius]
    exact_mod_cast (x.step β).div_eq_target_add y ▸ hy
  obtain _ | ⟨p, _ | _⟩ := l
  · simp at mem
  · rw [List.mem_singleton.1 mem]
  · simp at at_most_one

/-- Step 2: `lg (1/δ) ≤ C β`. -/
private theorem Valid.execs_le : x.execs ≤ 2 * leafCount x.ε + 8 := by
  have small : ((2 : ℚ) ^ leafCount x.ε)⁻¹ ≤ x.ε :=
    (inv_two_pow_leafCount_lt_abs hx.eps_pos.ne').le.trans_eq (abs_of_pos hx.eps_pos)
  refine (Nat.clog_le_iff_le_pow one_lt_two).2 (Nat.ceil_le.2 ?_)
  calc 1 / missBound x.ε = 2 ^ 8 / x.ε ^ 2 := by rw [missBound, one_div_div]
    _ ≤ 2 ^ 8 / ((2 : ℚ) ^ leafCount x.ε)⁻¹ ^ 2 := by gcongr
    _ = _ := by
      push_cast
      field_simp
      ring

variable (bits : leafCount x ≤ β)
include bits

/-- Step 3: `δ_Λ ≤ 2 e^(-x) = δ`, by Lemma A.5; here `λ₀ ≤ λ₁(Λ)`. -/
theorem Valid.mass_le : (x.step β).mass ≤ missBound x.ε := by
  have ⟨trace_eq, norm_eq⟩ := hx.trace_norm (β := β) one_pos
  simp only [one_smul] at trace_eq norm_eq
  refine (formMass_sub_one_le (hx.step bits).posDef_gramR hx.posDef_gramB.posSemidef trace_eq.le
    (one_div_pos.2 (mod_cast hx.sq_pos)) (norm_eq ▸ .zero) hx.one_le_log (fun z hz => ?_) hx.conc_hyp).trans_eq
    (by rw [hx.exp_neg_log]; ring)
  rw [Real.sq_sqrt (mod_cast hx.lam_pos.le), quad_gramB]
  exact_mod_cast hx.lam_le hz

/-- Step 3: `‖z‖ > λ₀/2` has probability at most `e^(-x) = δ/2`, by Lemma A.5 for `L`; here `z = y / 2ˡ`. -/
theorem Valid.pr_far_le : (fineLaw (2 ^ (x.step β).log) (x.step β).gramR).prob
    {y | x.lam / 4 < quad x.q.G⁻¹ fun i => (y i : ℚ) / 2 ^ (x.step β).log} ≤ missBound x.ε / 2 := by
  have hc : (0 : ℝ) < ((2 ^ (x.step β).log) ^ 2)⁻¹ := by positivity
  have ⟨trace_eq, norm_eq⟩ := hx.trace_norm (β := β) hc
  have tail := formLaw_ball_tail ((hx.step bits).posDef_gramR.smul hc) (hx.posDef_gramB.smul hc).posSemidef trace_eq.le
    (one_div_pos.2 (mod_cast hx.sq_pos)) (norm_eq ▸ .zero) (zero_le_one.trans hx.one_le_log) hx.conc_hyp one_half_pos
  rw [hx.exp_neg_log, smul_smul,
    show ((1 / 2 : ℝ) ^ 2)⁻¹ * ((2 ^ (x.step β).log) ^ 2)⁻¹ = 4 / ((2 ^ (x.step β).log : ℕ) : ℝ) ^ 2 by
    push_cast; field_simp; norm_num] at tail
  refine (PMF.pr_mono _ fun y hy => ?_).trans tail
  have e : (fun i => (y i : ℚ) / 2 ^ (x.step β).log) = (2 ^ (x.step β).log : ℚ)⁻¹ • fun i => (y i : ℚ) := by
    ext; simp [div_eq_inv_mul]
  rw [Set.mem_ofPred_eq, e, quad_smul_vec, inv_pow] at hy
  rw [Set.mem_ofPred_eq, one_div_mul_eq_div, hx.sq_radius, map_smul, Pi.smul_apply, quad_gramB]
  exact (Rat.cast_le.2 hy.le).trans_eq (by push_cast; rfl)

/-- Step 2: as `‖t - p‖ ≤ λ₀/2`, the output register, whose size depends on `r` and `β` only, holds the output. -/
theorem Valid.fits {y : Fin x.r → ℤ}
    (hy : (quad x.q.G⁻¹ fun i => (y i : ℚ) / 2 ^ (x.step β).log) ≤ x.lam / 4) (i) :
    |y i| * 2 < 2 ^ (x.step β).errWidth := by
  have hG := hx.valid.posDef
  have coord_le := coord_sq_le hG.inv (fun i => (y i : ℚ) / 2 ^ (x.step β).log) i
  rw [nonsing_inv_nonsing_inv _ hG.isUnit_det] at coord_le
  have form : leafCount x.q.G ≤ β := by have := leafCount_parts (x := x); omega
  have lam_le : x.lam ≤ 2 ^ (4 * β) := by
    have unit := hx.lam_le (z := Pi.single i 1) (by simp)
    rw [show (fun j => ((Pi.single i 1 : Fin x.r → ℤ) j : ℚ)) = Pi.single i 1 by ext; simp [Pi.single_apply]] at unit
    exact (unit.trans_eq (by simp [quad_apply])).trans
      ((le_abs_self _).trans (((Ht.inv_of_leafCount x.q.G).mono (by omega)).abs_le i i))
  have entry_lt : x.q.G i i < 2 ^ β := ((le_abs_self _).trans_lt (rat_abs_lt_two_pow_leafCount (x.q.G i i))).trans_le
    (pow_le_pow_right₀ one_le_two ((leafCount_entry_le x.q.G i i).trans form))
  have sq_lt : (y i / 2 ^ (x.step β).log * 2 : ℚ) ^ 2 < (2 ^ (3 * β)) ^ 2 :=
    calc (y i / 2 ^ (x.step β).log * 2 : ℚ) ^ 2 ≤ x.lam * x.q.G i i := by
          nlinarith [mul_le_mul_of_nonneg_left hy (hG.diag_pos (i := i)).le]
      _ < 2 ^ (4 * β) * 2 ^ β := mul_lt_mul' lam_le entry_lt hG.diag_pos.le (by positivity)
      _ ≤ (2 ^ (3 * β)) ^ 2 := by
          rw [← pow_add, ← pow_mul]
          exact pow_le_pow_right₀ one_le_two (by omega)
  have abs_lt := abs_lt_of_sq_lt_sq sq_lt (by positivity)
  rw [abs_mul, abs_div, abs_two, abs_of_pos (a := (2 : ℚ) ^ _) (by positivity), div_mul_eq_mul_div,
    div_lt_iff₀' (by positivity), ← pow_add] at abs_lt
  simp only [Step.errBits]
  exact_mod_cast abs_lt

variable (hs : Stops stop) {s : Long.Source} {D : CircuitSizes → Common.QuantumCircuit} {T : ℕ}
  {levels : Set ℕ} (h𝒞 : x.Implements β stop s D κ T 𝒞 levels)
include hs h𝒞

/-- Step 2: `P(z) ≥ 1 - δ` for `‖z‖ ≤ λ₀/2`, as all executions return «failure» with probability at most `δ`. -/
theorem Valid.le_success {y : Fin x.r → ℤ} (hy : (quad x.q.G⁻¹ fun i => (y i : ℚ) / 2 ^ (x.step β).log) ≤ x.lam / 4) :
    1 - missBound x.ε ≤ (x.step β).success (x.kernel β κ 𝒞) y := by
  obtain ⟨_, _, data⟩ := hx.decodeData
  refine (h𝒞.le_pr (good := (·.val = y)) (mod_cast hx.miss_pos.le) ?_).trans
    (PMF.pr_mono _ fun _ => Option.map_eq_some_iff.2)
  simp only [← Option.map_eq_some_iff]
  refine (hs.serves.prob_subst (hx.decoder_ok _) fun o => ¬(o.map (x.step β).scale).map Words.val = some y).trans
    ((prob_mono (t := tryBdd _ _ _ ((x.step β).target _) _) fun o ho missed => ?_).trans
      ((tryBdd_prob data).trans hx.pow_execs_le))
  obtain _ | l := o
  · rfl
  change ¬(((Option.bind (some l) List.head?).map fun p => (x.step β).target _ - fun i => (p i : ℚ)).map _).map _ = _
    at missed
  obtain rfl := hx.sure_list hy _ (ho.mono hs.serves.supp) l rfl
  have returned :
      (x.step β).target (Lwe.residueOf _ y) - (fun i => ((-fun i => y i / (2 ^ (x.step β).log : ℕ)) i : ℚ)) =
      fun i => (y i : ℚ) / 2 ^ (x.step β).log := by
    rw [(x.step β).div_eq_target_add y]
    ext
    simp
  refine (missed (congrArg some (.trans ?_ ((x.step β).val_scale (hx.fits bits hy))))).elim
  exact congrArg (fun z => ((x.step β).scale z).val) returned

/-- Step 3: `δ_𝒞 ≤ 3δ/2`. -/
theorem Valid.miss_le : (x.step β).miss (x.kernel β κ 𝒞) ≤ 3 / 2 * missBound x.ε :=
  ((x.step β).miss_le (x.kernel β κ 𝒞) (mod_cast hx.miss_pos.le) fun _ h => hx.le_success bits hs h𝒞 (not_lt.1 h)).trans
    ((add_le_add_right (hx.pr_far_le bits) _).trans_eq (by ring))

/-- Step 3: `δ_𝒞 ≤ 1/2`, `δ_Λ ≤ 1/3` and `(2 δ_𝒞 + 3 δ_Λ)^(1/2) ≤ (6 δ)^(1/2)`. -/
theorem Valid.sqrt_le : (x.step β).miss (x.kernel β κ 𝒞) ≤ 1 / 2 ∧ (x.step β).mass ≤ 1 / 3 ∧
    √(2 * (x.step β).miss (x.kernel β κ 𝒞) + 3 * (x.step β).mass) ≤ √(6 * missBound x.ε) := by
  have miss_le := hx.miss_le bits hs h𝒞
  have mass_le := hx.mass_le bits
  have delta_le := hx.miss_le_eps
  exact ⟨by linarith, by linarith, Real.sqrt_le_sqrt (by linarith)⟩

/-- Step 3: the distribution of the sample, by Proposition B.2 for `S`, `ε` and the center `ς⁻² c`. -/
theorem Valid.tv_le {ν : PMF (Fin x.r → ℤ)} (hν : (x.trial β κ 𝒞 output).HasLaw ν) :
    (∀ y ∈ ν.support, ∀ i, |y i| ≤ 2 ^ (3 * gramBits x.r β + 6)) ∧ ν.totalVariation x.law ≤ x.ε := by
  obtain ⟨miss_le, mass_le, root_le⟩ := hx.sqrt_le bits hs h𝒞
  obtain ⟨μ, isLaw, hasLaw⟩ := (hx.step bits).hasLaw_trial (K := x.kernel β κ 𝒞) (x := x.further)
    (V := fun d t => 𝒞.staged fun i => (input β κ d t).getLsbD i) (z := 𝒞.clear)
    (out := fun _ w => output (.ofFn w.1)) ⟨Ket.nsq_ket _,
    fun _ => Common.QuantumCircuit.mat_staged _ ▸ h𝒞.wf.isUnitary_block _,
    fun _ => by rw [kernel, Common.QuantumCircuit.mat_staged, ← h𝒞.wf.law_block, PMF.map_comp]; rfl⟩
  obtain rfl := hasLaw.unique hν
  refine ⟨fun y hy => ?_, hx.law_step ▸ ((hx.step bits).tv_le isLaw miss_le mass_le).trans ?_⟩
  · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact fun i => (w.abs_val_le i).trans
      (pow_le_pow_right₀ one_le_two (x.step β).outWidth_le)
  · linarith [sqrt_missBound_lt hx.eps_pos]

end DgsQuery

/-- The inputs of Theorem B (d), of size `2^((k_*² lg 2n + k_*⁴)²) + β`. -/
@[expose, reducible] def dgsCtx : Ctx :=
  .two {x : DgsQuery // x.Valid} (fun x => enc x.1) (fun x => budget x.1.n (x.1.k + 1)) fun x => leafCount x.1

/-- For each input a circuit, and how the register of `y` is read off its outcome. -/
abbrev DgsCircuits : Type := ∀ x : DgsQuery, Stream × (List Bool → Fin x.r → ℤ)

/-- The algorithm of Theorem B (d): execute the circuit `J x` and measure the register of `y`. -/
@[expose] def dgsDraw (J : DgsCircuits) (x : DgsQuery) : Alg runSig (Fin x.r → ℤ) := (J x).1.run (J x).2

variable (stop : ∀ x : FiltQuery, Alg runSig (trySig.Answer x)) (J : DgsCircuits)

/-- ONE program carries out the decoder; the circuits are those of Construction B.1 for the circuits `D` of Lemma 13.1
for this program, and one program constructs and executes them. They serve all queries with the same parameters. -/
structure DgsJobs : Prop where
  feas : Feas dgsCtx (fun _ => runAns) fun x => dgsDraw J x.1
  sized : Sized dgsCtx 0 0 fun x => dgsDraw J x.1
  right : ∃ (s : Long.Source) (D : CircuitSizes → Common.QuantumCircuit) (e : ℕ) (C : ℕ × ℕ) (tier : ℕ → BinaryTree → ℕ)
    (τ : Set (List Bool) → Stream.Rest), AsPrinted s.prog D ∧ Simulates s.prog D ∧
    ∀ x : DgsQuery, x.Valid → let κ := (leafCount x + 2) ^ e; ∃ 𝒞,
      (∀ d : DgsQuery.Inputs DgsQuery.Valid x.n x.r (leafCount x) x.ε,
        (DgsQuery.of x.n x.ε d.1).Implements (leafCount x) stop s D κ (budgetTime C x.n (x.k + 1) κ) 𝒞
          {tier κ (enc (x.n, x.k))}) ∧
      ∀ ok : DgsQuery → Prop, ok x → (∀ y, ok y → y.Valid) →
        ∃ R ∈ x.onInput κ 𝒞 ok DgsQuery.output, (J x).1.RunsAfter (τ (.range R.bits)) (J x).2 R

variable {stop J}

open DgsQuery (poly_n poly_q poly_c poly_ε poly_sq)

private derive_poly DgsQuery.lam given unary DgsQuery.r

private theorem poly_dgsCtx : Poly dgsCtx fun x => x.1 := ⟨.inp, .two_of_two⟩

private theorem pbd_budget : PBd dgsCtx fun x => budget x.1.n (x.1.k + 1) := .one_of_two

private derive_poly DgsQuery.size [Size.Polys.of_bits, DgsQuery.un_gramBits] as Size.Polys

/-- The ring degree, the rank, the bound `β` and `ε`. -/
private structure DgsPar : Type where
  (n r β : ℕ)
  ε : ℚ
  le : r ≤ β
  bits : leafCount n + leafCount ε ≤ β

private abbrev DgsPar.shown (p : DgsPar) := (p.n, UnaryNumber.mk p.r, UnaryNumber.mk p.β, p.ε)

/-- The parameters are given. -/
private abbrev dgsPars : Ctx := .two DgsPar (fun p => enc p.shown) (fun p => budget p.n (p.r / p.n + 1)) DgsPar.β

/-- The inputs are the queries of at most `β` bits. -/
private noncomputable abbrev dgsInputs : QCtx :=
  (QCtx.of dgsPars).reg fun p => DgsQuery.Inputs DgsQuery.Valid p.n p.r p.β p.ε

/-- The query that consists of the parameters and the input. -/
private noncomputable abbrev queryAt (j : dgsInputs.all.ι) : DgsQuery := .of j.1.n j.1.ε j.2.1.1

private theorem DgsPar.leafCount_shown_le (p : DgsPar) : leafCount p.shown ≤ 3 * p.β + 2 := by
  change leafCount p.n + (leafCount (UnaryNumber.mk p.r) + (leafCount (UnaryNumber.mk p.β) + leafCount p.ε)) ≤
    3 * p.β + 2
  have unary (n : ℕ) : leafCount (UnaryNumber.mk n) = n + 1 := by simp [leafCount]
  linarith [p.le, p.bits, unary p.r, unary p.β]

private theorem poly_dgsPars : Poly dgsPars DgsPar.shown :=
  ⟨.inp, (((PBd.const 3).mul .two_of_two).add (.const 2)).of_le DgsPar.leafCount_shown_le⟩

private theorem polyU_budget : PolyU dgsPars fun p => budget p.n (p.r / p.n + 1) :=
  have hn : Poly dgsPars DgsPar.n := poly_dgsPars.fst
  have hk := (poly_dgsPars.snd.fst.un_div hn).un_succ
  .of_bd (by poly [budget]) .one_of_two

/-- Polynomial bounds are computed in unary, by their exponents in the two parts of the size. -/
private theorem unary_dgsPars : dgsPars.Unary := fun _ h => by
  have power {x} (hx : Poly dgsPars x) (d : ℕ) : Poly dgsPars fun i => x i ^ d :=
    hx.nat_pow (.of_bd (.const d) (.const d))
  have size : Poly dgsPars DgsPar.β := PolyU.toPoly poly_dgsPars.snd.snd.fst
  obtain ⟨d, lt⟩ := h.exists_two
  exact ⟨_, .of_bd ((power (.const 2) d.1).nat_mul ((power polyU_budget.toPoly.nat_succ d.2.1).nat_mul
      (power size.nat_succ d.2.2)))
    (((PBd.const 2).pow d.1).mul (((PBd.one_of_two.add (.const 1)).pow d.2.1).mul
      ((PBd.two_of_two.add (.const 1)).pow d.2.2))), fun i => (lt i).le⟩

private theorem ok_dgsInputs : dgsInputs.Ok :=
  have parameters : (QCtx.of dgsPars).Ok :=
    ⟨unary_dgsPars, .refl, poly_dgsPars.2, .refl, _, .sz, fun _ => Nat.lt_two_pow_self⟩
  parameters.ext (.of_le .two_of_two fun p d _ => (DgsQuery.of p.n p.ε d.1).leafCount_data_le.trans d.2.2)

private theorem poly_query {Γ : Ctx} {p : Γ.ι → DgsPar}
    {d : ∀ i, DgsQuery.Inputs DgsQuery.Valid (p i).n (p i).r (p i).β (p i).ε} (parameters : Poly Γ fun i => (p i).shown)
    (input : Poly Γ d) (hβ : PBd Γ fun i => (p i).β) : Poly Γ fun i => DgsQuery.of (p i).n (p i).ε (d i).1 :=
  have data : Poly Γ fun i => (d i).1 := input.of_enc fun _ => rfl
  (Poly.dgsQuery_mk parameters.fst data.fst data.snd.fst parameters.snd.snd.snd data.snd.snd).resize
    (hβ.of_le fun i => (d i).2.2)

private theorem poly_queryAt : Poly dgsInputs.all queryAt :=
  poly_query (ok_dgsInputs.poly poly_dgsPars) .var (ok_dgsInputs.pbd .two_of_two)

private theorem poly_further {Γ : Ctx} {x : Γ.ι → DgsQuery} (hx : Poly Γ x) (dual : Poly Γ fun i => (x i).q.dual) :
    Poly Γ fun i => (x i).further := (poly_n hx).mk (dual.mk ((poly_ε hx).mk (DgsQuery.lam.poly hx)))

private theorem polys_dgsSize : Size.Polys dgsPars fun p => DgsQuery.size p.r p.β p.ε :=
  DgsQuery.size.polys poly_dgsPars.snd.fst poly_dgsPars.snd.snd.fst poly_dgsPars.snd.snd.snd

/-- Step 2: every execution of the decoder terminates within the bound, as `lg (1/δ) ≤ C β`. -/
@[poly]
theorem Stops.prompt_decoder (h : Stops stop) {Γ : Ctx} {x : Γ.ι → DgsQuery} {β : Γ.ι → ℕ}
    {t : ∀ i, Words (x i).r ((x i).step (β i)).log} (further : Poly Γ fun i => (x i).further) (hβ : PolyU Γ β)
    (ht : Poly Γ t) (valid : ∀ i, (x i).Valid) (hb : PBd Γ fun i => budget (x i).n ((x i).k + 1)) :
    Long.Prompt Γ fun i => (x i).quantumDecoder (β i) stop (t i) := by
  have dual : Poly Γ fun i => (x i).q.dual := further.snd.fst
  have hε : Poly Γ fun i => (x i).ε := further.snd.snd.fst
  have lam : Poly Γ fun i => (x i).lam := further.snd.snd.snd
  have hs := DgsQuery.size.polys dual.given_rank hβ hε
  have hn : PolyU Γ fun i => (x i).n := .of_le further.fst dual.given_rank fun i =>
    (Nat.le_mul_of_pos_left _ (valid i).pos).trans_eq (valid i).valid.rank_eq.symm
  have execs : PolyU Γ fun i => (x i).execs := .resize_un (by poly [DgsQuery.execs])
    ((((PBd.const 2).mul hε.leafCount).add (.const 8)).of_le fun i => (valid i).execs_le)
  have between_calls : Feas Γ (fun _ => tryAns) fun i => (x i).decoder (t i) := by
    refine .step_share (hs.target ht) fun hτ => ?_
    have list := Feas.tryBdd execs.weaken hn.weaken dual.weaken hτ (lam.weaken.rat_div (.const 4))
      (fun p => (valid p.1).dual) fun p => div_pos (valid p.1).lam_pos four_pos
    refine list.bind (.step _ ((Poly.var.option_bind Poly.var.list_head?).option_map ?_))
    exact hτ.weaken.weaken.pi_sub (Poly.var.fun_map (φ := fun _ => Int.cast) Poly.var.rat_intCast)
      (Poly.var.fst.rat_sub Poly.var.snd)
  have in_rank i : ((x i).decoder (t i)).Asks tryAns fun y => budget y.n (max y.k 2) ≤ budget (x i).n ((x i).k + 1) :=
    ((valid i).decoder_asks _).mono fun y ⟨_, degree, rank⟩ => by
      rw [degree, rank, max_eq_left (Nat.succ_le_succ (valid i).pos)]
  refine h.serves.prompt_subst
    (t := fun i => ((x i).decoder (t i)).bind fun o => .pure (o.map ((x i).step (β i)).scale))
    (between_calls.bind (.pure (Poly.var.option_map (hs.weaken.weaken.scale .var))))
    (fun i => (((valid i).decoder_ok _).and (in_rank i)).bind fun _ _ => .pure) hb execs.un_succ.un_succ.bd fun i T =>
      (tryBdd_wp (τ := ((x i).step (β i)).target (t i)) (valid i).decodeData.choose_spec.choose_spec).trans ?_
  norm_cast
  nlinarith

private theorem poly_input {Γ : Ctx} {a β κ r : Γ.ι → ℕ} {d : ∀ i, DgsQuery.Further (r i)} {α : Γ.ι → Type}
    [∀ i, Enc (α i)] {t : ∀ i, α i} (ha : PolyU Γ a) (hβ : PolyU Γ β) (hκ : PolyU Γ κ) (hd : Poly Γ d)
    (ht : Poly Γ t) : Poly Γ fun i (k : Fin (a i)) => (DgsQuery.input (β i) (κ i) (d i) (t i)).getLsbD k := by
  have bits := Poly.list_take_un ((Poly.const (UnaryNumber.mk 64)).un_mul hκ) (hd.mk (hβ.mk ht)).enc.val_prefixCode
  have padded : Poly Γ fun i (k : Fin (a i)) =>
      ((enc (d i, UnaryNumber.mk (β i), t i)).prefixCode.take (64 * κ i)).getD k false :=
    .lam (.fin ha) (bits.weaken.list_getD Poly.var.fin_val (.const false))
  refine padded.congr fun i => funext fun k => ?_
  by_cases fits : k < 64 * κ i <;> simp [DgsQuery.input, Common.word, bitsOf_eq, BitVec.getLsbD_ofFnLE, fits]

private theorem poly_output {Γ : Ctx} {r w : Γ.ι → ℕ} {l : Γ.ι → List Bool} (hr : PolyU Γ r) (hw : PolyU Γ w)
    (hl : Poly Γ l) : Poly Γ fun i => DgsQuery.output (r := r i) (w := w i) (l i) := by
  have := (PolyDec.words hr hw).app hl.list_tail.val_parse
  poly [DgsQuery.output]

/-- Step 2: ONE program carries out the decoder within `2^(C log² m_*) β^C` steps. -/
theorem Stops.exists_decoder (h : Stops stop) : ∃ᵈ (s : Long.Source) (C : ℕ × ℕ), ∃ tier : ℕ → BinaryTree → ℕ,
    ∀ x : DgsQuery, x.Valid → ∀ β t κ, Long.Runs s κ (enc (x.further, UnaryNumber.mk β, t)) (x.quantumDecoder β stop t)
      (budgetTime C x.n (x.k + 1) κ) {tier κ (enc (x.n, x.k))} := by
  let ι := Σ (x : {x : DgsQuery // x.Valid}) (β : ℕ), Words x.1.r (x.1.step β).log
  let shown (p : ι) := (p.1.1.further, UnaryNumber.mk p.2.1, p.2.2)
  have given := (Poly.given (x := shown)).fst
  have degree : Poly (.given shown) fun p => p.1.1.n := given.fst
  have rank := given.snd.fst.given_rank.un_div degree
  have timed : Poly (budgeted (fun p : ι => p.1.1.n) (fun p => p.1.1.k + 1) fun p => enc (shown p)) shown :=
    polyT_budgeted
  obtain ⟨s, C, executes⟩ := (h.prompt_decoder timed.fst timed.snd.fst timed.snd.snd (·.1.2)
    pbd_budgeted).performs_self 1 (fun _ => Nat.le_add_left ..)
    (degree.budgetExp rank.toPoly.nat_succ) (fun _ => le_rfl) (fun _ => (pow_one _).ge)
    (key := fun p => enc (p.1.1.n, p.1.1.k)) (.of_enc fun (n, k) => budgetExp n (k + 1))
  exact ⟨s, C, executes.imp fun _ executes x hx β t => executes ⟨⟨x, hx⟩, β, t⟩⟩

/-- The parameters are given, and bounds are polynomial in `β`. -/
private abbrev shortPars : Ctx := ⟨DgsPar, fun p => enc p.shown, DgsPar.β⟩

private theorem poly_shortPars : Poly shortPars DgsPar.shown :=
  ⟨.inp, (((PBd.const 3).mul .sz).add (.const 2)).of_le DgsPar.leafCount_shown_le⟩

private theorem polys_shortSize : Size.Polys shortPars fun p => DgsQuery.size p.r p.β p.ε :=
  DgsQuery.size.polys poly_shortPars.snd.fst poly_shortPars.snd.snd.fst poly_shortPars.snd.snd.snd

/-- The input of the decoder has `poly(β)` bits. -/
private theorem exists_inputBits : ∃ b, PBd shortPars b ∧
    ∀ (j : dgsInputs.all.ι) (t : Words j.1.r ((queryAt j).step j.1.β).log),
      bitSize ((queryAt j).further, UnaryNumber.mk j.1.β, t) ≤ b j.1 := by
  let Δ := shortPars.all fun p => DgsQuery.Inputs DgsQuery.Valid p.n p.r p.β p.ε
  have query := poly_query (Γ := Δ) poly_shortPars.weaken .var PBd.sz.weaken
  have input : Poly (Δ.all fun j => Words j.1.r (DgsQuery.size j.1.r j.1.β j.1.ε).log)
      fun p => ((DgsQuery.of p.1.1.n p.1.1.ε p.1.2.1.1).further, UnaryNumber.mk p.1.1.β, p.2.1) :=
    (poly_further query (poly_q query).given_dual).weaken.mk (poly_shortPars.snd.snd.fst.weaken.weaken.mk .var)
  obtain ⟨_, bound, any_coset⟩ := input.enc.val_prefixCode.un_length.bd.of_ext
    (Small.weaken (polys_shortSize.reg_words polys_shortSize.log))
  obtain ⟨b, hb, any_data⟩ := bound.of_ext
    (.of_le .sz fun p d _ => (DgsQuery.of p.n p.ε d.1).leafCount_data_le.trans d.2.2)
  exact ⟨b, hb, fun j t => (any_coset ⟨j.1, j.2.1, trivial⟩ t trivial).trans (any_data j.1 j.2.1 trivial)⟩

/-- Step 2: registers of `poly(β)` qubits suffice; the output register holds the outputs by `DgsQuery.Valid.fits`. -/
private theorem exists_registers : ∃ᵈ e : ℕ,
    (∀ (j : dgsInputs.all.ι) (t : Words j.1.r ((queryAt j).step j.1.β).log),
      bitSize ((queryAt j).further, UnaryNumber.mk j.1.β, t) ≤ 64 * (j.1.β + 2) ^ e) ∧
    ∀ (p : DgsPar) (y : Words p.r (DgsQuery.size p.r p.β p.ε).errWidth), bitSize y < (p.β + 2) ^ e := by
  obtain ⟨a, ha, input_le⟩ := exists_inputBits
  obtain ⟨b, hb, output_le⟩ := polys_shortSize.reg_words polys_shortSize.errWidth
  obtain ⟨e, le⟩ := (ha.max ((PBd.const 2).mul hb)).exists_le
  refine ⟨e, fun j t => ?_, fun p y => ?_⟩
  · exact (input_le j t).trans (((le_max_left ..).trans (le j.1)).trans (Nat.le_mul_of_pos_left _ (by decide)))
  · exact (enc y).length_prefixCode.le.trans
      ((Nat.mul_le_mul_left 2 (output_le p y trivial)).trans ((le_max_right ..).trans (le p)))

/-- The data of Construction B.1 and the further input of the decoder; the lattice `Λ = M*` is formed once. -/
private theorem poly_regevData : Poly dgsInputs.all fun j =>
    (((queryAt j).step j.1.β).gram, (queryAt j).c, (queryAt j).further) :=
  poly_queryAt.share fun query => (poly_q query).given_dual.share fun dual =>
    have gram := ((Given.poly_G dual).matrix_scale (poly_sq query).weaken).resize
      ((polys_dgsSize.le ok_dgsInputs.up).bits.bd.weaken.weaken.of_le fun p =>
        (Nat.le_add_right ..).trans (DgsQuery.bitlen_step_le p.1.1.2.1.2.2))
    gram.mk ((poly_c query).weaken.mk (poly_further query.weaken dual))

/-- Construction B.1 for circuits `𝒞 p` that are constructed from the parameters in time polynomial in the bound;
each is constructed once. -/
private theorem ctrial_dgs {κ : DgsPar → ℕ} {𝒞 : DgsPar → Common.QuantumCircuit} (hκ : PolyU dgsPars κ)
    (h𝒞 : Poly dgsPars 𝒞)
    (wf : ∀ p, (𝒞 p).WellFormed) :
    CTrial dgsInputs 0 0 fun j => (queryAt j).trial j.1.β (κ j.1) (𝒞 j.1) DgsQuery.output := by
  let R := dgsInputs.extPar (fun _ => Common.QuantumCircuit) fun p D => D = 𝒞 p
  have ok : R.Ok := ok_dgsInputs.extPar ..
  have built : Poly R.par fun p => 𝒞 p.1 := Poly.var.congr (·.2.2)
  have hs := polys_dgsSize.le ok_dgsInputs.up
  let F : Family R := ⟨fun p => DgsQuery.size p.1.r p.1.β p.1.ε, fun j => ((queryAt j.1).step j.1.1.β).gram,
    fun j => (queryAt j.1).c⟩
  have data := poly_regevData.le (Δ := R.all) Ctx.Le.refl.ext
  have circuit := ok.poly built
  let Q := R.ext (fun j => DgsQuery.Further j.1.1.r) fun j d => d = (queryAt j.1).further
  have written : Q.Ok := ok.ext data.snd.snd.small
  have cosets : Small R.all (fun j => Words j.1.1.r (F.step j).log) ⊤ := (hs.reg_words hs.log).weaken
  have bits : Poly (Q.all.all fun p => Words p.1.1.1.r (F.step p.1).log) fun p (i : Fin (𝒞 p.1.1.1.1).inputQubits) =>
      (DgsQuery.input p.1.1.1.1.β (κ p.1.1.1.1) p.1.2.1 p.2.1).getLsbD i :=
    poly_input circuit.circuit_a.weaken⁺ (ok_dgsInputs.poly poly_dgsPars.snd.snd.fst).weaken⁺
      (ok_dgsInputs.poly hκ).weaken⁺ Poly.var.weaken .var
  have unitary : QStg (Q.reg fun p => Words p.1.1.1.r (F.step p.1).log) True ⊤ ⊤ fun p =>
      (𝒞 p.1.1.1.1).staged fun i => (DgsQuery.input p.1.1.1.1.β (κ p.1.1.1.1) p.1.2.1 p.2.1).getLsbD i :=
    .circuit (written.ext cosets.weaken) (D := fun p => 𝒞 p.1) built (fun p => wf p.1) bits
  have output : Poly ((R.reg fun j => Words j.1.1.r (F.step j).log).on fun p => (𝒞 p.1.1.1).Work) fun p =>
      DgsQuery.output (r := p.1.1.1.1.r) (w := (F.step p.1.1).errWidth) (.ofFn p.2.1.1) :=
    poly_output hs.m.weaken⁺ hs.errWidth.weaken⁺ Poly.var.fst.ofFn_fun
  have whole := Family.Polys.stg_trial (F := F) ok (fun j => j.1.2.1.2.1.step j.1.2.1.2.2)
    (out := fun _ _ w => DgsQuery.output (.ofFn w.1)) circuit.reg_work output polys_dgsSize.weaken
    circuit.circuit_clear data
    (V := fun j d t => (𝒞 j.1.1).staged fun i => (DgsQuery.input j.1.1.β (κ j.1.1) d t).getLsbD i) unitary
  exact .ofShort (P := ⊤) ⟨ok_dgsInputs, poly_dgsPars.2⟩ (.const 0) (.known ok_dgsInputs h𝒞 whole)
    Poly.var.fst.snd.words_val

/-- The parameters of a query, with its bit length for `β`. -/
private abbrev DgsQuery.par (x : DgsQuery) : DgsPar :=
  ⟨x.n, x.r, leafCount x,
    x.ε, ((Enumeration.card_fin _).ge.trans (card_lt_leafCount x.c).le).trans (by rw [leafCount_parts]; omega),
    by rw [leafCount_parts]; omega⟩

/-- Step 2: by Lemma 13.1 the decoder is implemented by a single circuit, which is put into Construction B.1. -/
theorem Stops.exists_dgsJobs (h : Stops stop) : ∃ J, DgsJobs stop J := by
  classical
  obtain ⟨e, input_fits, output_fits⟩ := exists_registers
  obtain ⟨s, C, tier, executes⟩ := h.exists_decoder
  obtain ⟨D, hD, printed, simulates⟩ := Deferred.oneCircuit (s.listed _)
  let κ (p : DgsPar) := (p.β + 2) ^ e
  let T (p : DgsPar) := budgetTime C p.n (p.r / p.n + 1) (κ p)
  let 𝒞 (p : DgsPar) := D ([⟨κ p⟩], ⟨64 * κ p⟩, ⟨T p⟩, ⟨κ p⟩)
  have hκ : PolyU dgsPars κ := (poly_dgsPars.snd.snd.fst.un_add (.un_const 2)).un_pow e
  have words := (Poly.const (UnaryNumber.mk 64)).un_mul hκ
  have hT : PolyU dgsPars T := (polyU_budget.un_pow C.1).un_mul (words.un_pow C.2)
  have rank : PolyU dgsInputs.all (·.1.r) := ok_dgsInputs.poly poly_dgsPars.snd.fst
  have trial := ctrial_dgs hκ (𝒞 := 𝒞) (hD.call ((Poly.cons hκ .nil).mk (Poly.mk words (Poly.mk hT hκ))))
    fun p => (simulates [κ p] ..).1
  obtain ⟨J, rd, feas, ⟨_, hB, _, hp, sized⟩, τ, blind, family⟩ := trial.run_family (f := fun _ y => y)
    (dec := fun _ => dec) ((PolyDec.pi (.fin rank.weaken) .int).app .var) fun _ => dec_enc
  let j (x : dgsCtx.ι) : dgsInputs.all.ι := ⟨x.1.par, ⟨(x.1.q, x.1.c, x.1.sq), x.2, le_rfl⟩, trivial⟩
  have parameters : Poly dgsCtx fun x => x.1.par.shown :=
    (poly_n poly_dgsCtx).mk ((poly_q poly_dgsCtx).given_rank.mk (poly_dgsCtx.un_leafCount.mk (poly_ε poly_dgsCtx)))
  have data : Poly dgsCtx fun x => (j x).2.1 :=
    ((poly_q poly_dgsCtx).mk ((poly_c poly_dgsCtx).mk (poly_sq poly_dgsCtx))).of_enc fun _ => rfl
  have told : dgsCtx.Le dgsInputs.all j :=
    (Ctx.Le.of_two (φ := fun x : dgsCtx.ι => x.1.par) parameters.1 (by exact pbd_budget)
      (by exact poly_dgsCtx.leafCount)).cut data
      fun _ => trivial
  let circuits : DgsCircuits := fun x =>
    if h : x.Valid then (J (j ⟨x, h⟩), rd (j ⟨x, h⟩)) else (⟨0, .nil, [], false⟩, 0)
  have draw (x : dgsCtx.ι) : (J (j x)).run (rd (j x)) = dgsDraw circuits x.1 := by
    simp only [circuits, dgsDraw, dite_eq_left x.2]
  have small : Sized dgsCtx 0 0 fun x => (J (j x)).run (rd (j x)) :=
    ⟨_, hB.le told, _, hp.le told, fun x => sized (j x)⟩
  let contents (p : (x : DgsQuery) × {ok : DgsQuery → Prop // ok x}) := Set.range
    fun d : DgsQuery.Inputs p.2.1 p.1.n p.1.r (leafCount p.1) p.1.ε => (enc p.1.par.shown ⫶ enc d).prefixCode
  have tells : Indifferent (Function.onFun Eq contents) fun p => τ p.1.par := fun p _ same =>
    blind _ _ (BinaryTree.eq_of_range_prefixCode ⟨(p.1.q, p.1.c, p.1.sq), p.2.2, le_rfl⟩ same)
  obtain ⟨rest, found⟩ := tells.exists_comp
  refine ⟨circuits, (feas.le told).congr draw, funext draw ▸ small, s, D, e, C, tier, rest, printed, simulates,
    fun x hx => ?_⟩
  simp only [circuits, dite_eq_left hx]
  refine ⟨𝒞 x.par, fun d => ?_, fun ok self valid => ⟨_, ⟨self, rfl⟩, ?_⟩⟩
  · exact ⟨simulates, rfl, input_fits ⟨x.par, d, trivial⟩, output_fits x.par, fun t => executes _ d.2.1 _ t _⟩
  · let φ (d : DgsQuery.Inputs ok x.n x.r (leafCount x) x.ε) : dgsInputs.all.ι :=
      ⟨x.par, ⟨d.1, valid _ d.2.1, d.2.2⟩, trivial⟩
    have runs := family (φ := φ) (x := ⟨(x.q, x.c, x.sq), self, le_rfl⟩) (o := fun _ => Trial.out _)
      ⟨fun _ _ => rfl, fun _ _ e => Subtype.ext (Enc.Injective.inj (BinaryTree.cons.inj e).2)⟩ fun _ => rfl
    exact (found ⟨x, ok, self⟩ ▸ runs : (_ : Stream).RunsAfter (rest _) _ _)

/-- Theorem B (d), for the algorithms that call it: the law of the sample and the time of a call. -/
theorem DgsJobs.samples (h : DgsJobs stop J) (hs : Stops stop) : Samples (dgsDraw J) := by
  have ⟨_, _, _, _, _, _, _, _, right⟩ := h.right
  have law x (hx : x.Valid) : (J x).1.law.map (J x).2 ∈ dgsLaws x := by
    obtain ⟨_, h𝒞, runs⟩ := right x hx
    obtain ⟨_, ⟨_, rfl⟩, runs⟩ := runs _ hx fun _ => id
    exact (hx.tv_le le_rfl hs (h𝒞 ⟨(x.q, x.c, x.sq), hx, le_rfl⟩) runs.runsOn.hasLaw).imp_right fun near _ => near
  have small : Small dgsCtx (fun x => Fin x.1.r → ℤ) fun x y => y ∈ ((J x.1).1.law.map (J x.1).2).support :=
    (Small.dgsAns poly_dgsCtx (Given.poly_G (poly_q poly_dgsCtx))).mono fun x => (law x.1 x.2).1
  have timed : Long.Prompt dgsCtx fun x => dgsDraw J x.1 := (Timed.run h.feas h.sized small).mono (by simp) (by simp)
  exact ⟨fun _ a ⟨_, hμ, ha⟩ => hμ.1 a ha, fun x hx => ((J x).1.sure_run _).mono (law x hx).1, fun _ => trivial,
    fun x hx f => (Stream.wp_run ..).trans_le (Laws.le_fn (L := dgsLaws) (p := 0) (law x hx)),
    fun Γ x valid hx hb => Timed.le (Γ := dgsCtx) (φ := fun i => ⟨x i, valid i⟩) timed (.of_two hx.1 hb hx.2)⟩

end QL
