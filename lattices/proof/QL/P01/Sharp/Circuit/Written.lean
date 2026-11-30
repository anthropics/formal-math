/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Circuits.Sharp
import QL.P01.Ball.Written
import QL.P01.Sharp.Circuit.Samples
import QL.P01.Sharp.Circuit.Trusted
import QL.P01.Adjoint.Poly.Params
import QL.P01.LongCircuits.Bridge
import QL.P01.LongCircuits.Draws
import QL.Data.Sizes.Rules
import QL.Num.Logs.Basic
import QL.Quantum.Staged.Written.Uniform
public import QL.P01.Sharp.Circuit.Decoder
public import QL.P01.Part1.Written.Basic
import QL.P01.Adjoint.Chains.Params

/-! # The circuits of Propositions 38.1 and 38.2 (a) are written out -/

public section

namespace QL.Iso

open IntLat Ball Sharp Four Adjoint

/-- A number between `𝖲_k(r, R)` and `3 𝖲_k(r, R)` that is computed. -/
@[expose] def szNat (k r : ℕ) (Rsq : ℚ) : ℕ :=
  min (r ^ 2 + 1) (C₄ * (k * r) + sqrtUp (C₄ ^ 2 * (k * r) * lam r Rsq ^ 2 : ℕ)) ^ (kap Rsq + C₄)

theorem szNat_bounds {k r : ℕ} {Rsq : ℚ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hR : 1 ≤ Rsq) :
    szK k r Rsq ≤ szNat k r Rsq ∧ szNat k r Rsq ≤ 3 * szK k r Rsq := by
  set y : ℝ := C₄ * (k * r + √(k * r) * lam r Rsq) with hy
  have sqrt_eq : √((C₄ ^ 2 * (k * r) * lam r Rsq ^ 2 : ℕ) : ℝ) = C₄ * (√(k * r) * lam r Rsq) := by logs
  have lower := (sqrtUp_bounds (C₄ ^ 2 * (k * r) * lam r Rsq ^ 2 : ℕ)).1
  have upper := (sqrtUp_bounds (C₄ ^ 2 * (k * r) * lam r Rsq ^ 2 : ℕ)).2
  rw [Rat.cast_natCast, sqrt_eq] at lower upper
  have kap_le : kap Rsq ≤ C₄ * lam r Rsq := by
    have := kap_le_max hr hR
    have := two_le_lam hr hR
    simp only [C₄]
    omega
  have exponent : ((kap Rsq + C₄ : ℕ) : ℝ) ≤ y := by
    calc ((kap Rsq + C₄ : ℕ) : ℝ) ≤ C₄ * (1 + 1 * lam r Rsq) := by logs
      _ ≤ C₄ * (k * r + √(k * r) * lam r Rsq) := by gcongr <;> logs
  have pos : (0 : ℝ) < (kap Rsq + C₄ : ℕ) := by logs [seven_le_kap (Rsq := Rsq)]
  rw [szK, szNat, Nat.cast_pow, Nat.cast_min]
  generalize sqrtUp _ = root at lower upper ⊢
  generalize kap Rsq + C₄ = e at exponent pos ⊢
  refine ⟨by gcongr <;> push_cast <;> linarith, ?_⟩
  calc _ ≤ (min ((r : ℝ) ^ 2 + 1) y * (1 + (e : ℝ)⁻¹)) ^ e := by
        rw [min_mul_of_nonneg _ _ (by positivity)]
        gcongr <;> logs [hy]
    _ ≤ _ := by
        rw [mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.one_add_inv_pow_le_exp.trans Real.exp_one_lt_three.le) (by positivity)

theorem poly_szNat {Γ : Ctx} {k r : Γ.ι → ℕ} {Rsq : Γ.ι → ℚ} (hk : PolyU Γ k) (hr : PolyU Γ r) (hR : Poly Γ Rsq) :
    Poly Γ fun i => szNat (k i) (r i) (Rsq i) := by poly [szNat]

theorem szNat_pos {k r : ℕ} {Rsq : ℚ} : 0 < szNat k r Rsq :=
  Nat.pow_pos (lt_min (Nat.succ_pos _) (Nat.add_pos_right _ (sqrtUp_pos _)))

theorem szNat_le_mul {k r β : ℕ} {Rsq : ℚ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hR : 1 ≤ Rsq) (hβ : 1 ≤ β) :
    szNat k r Rsq ≤ (β + 2) * szK k r Rsq :=
  (szNat_bounds hk hr hR).2.trans
    (mul_le_mul_of_nonneg_right (mod_cast Nat.add_le_add_right hβ 2) (zero_le_one.trans (one_le_szK hk hr)))

section
variable {m β k : ℕ} {Rsq τ : ℚ} (x : SharpData m β k Rsq)

instance : Enc.Injective (SharpData m β k Rsq) :=
  ⟨fun ⟨G, W, t, _, _, _, _⟩ ⟨G', W', t', _, _, _, _⟩ e => by
    cases Enc.Injective.inj (a₁ := (G, W, t)) (a₂ := (G', W', t')) e
    rfl⟩

theorem SharpData.input (hm : 1 ≤ m) (le : m ≤ β) (hk : 1 ≤ k) (pos : 0 < Rsq)
    (bits : leafCount Rsq ≤ β) : Sharp.Input β k Rsq x.G x.W x.t :=
  ⟨⟨hm, le, pos, bits, x.bits, x.form, (isFrame_sharp_iff x.form).1 x.frame⟩, hk, x.rank⟩

end

/-- The range of the parameters `k`, `ε` and `R₁²` of Proposition 38.1. -/
private structure ListRange (β k : ℕ) (ε Rsq : ℚ) : Prop where
  one_le : 1 ≤ k
  eps : 0 < ε
  pos : 0 < Rsq
  bits : leafCount Rsq ≤ β

variable {𝒢 : GateSet} {table : BinaryTree} (words : 𝒢.Worded table)
include words

/-- A circuit of size `a q ⌊𝖲_k'(m + 1, R)⌋ poly(β)` and space `q poly(β)` is written out. -/
private theorem exists_written [Extra] [Extra.In 𝒢] {α : Type} [Enc α] {ok : α → ℕ → Prop} {X Y : Par ok → Type}
    [∀ i, Enc (X i)] [∀ i, Enc.Injective (X i)] [∀ i, Enc (Y i)] {R : ∀ i, X i → Trial (List (Y i))}
    {a k n : Par ok → ℕ} {τ Rsq : Par ok → ℚ} (ha : Poly (given ok) a) (hk : PolyU (given ok) k)
    (hτ : Poly (given ok) τ) (hR : Poly (given ok) Rsq) (pos : ∀ i, 1 ≤ a i) (one : ∀ i, 1 ≤ radius (τ i) (Rsq i))
    (h : RTrial (reading X)
      (fun i => a i * (listDen i.r (τ i) (Rsq i) * szNext (k i) i.r (radius (τ i) (Rsq i))))
      (fun i => listDen i.r (τ i) (Rsq i)) n (fun j => R j.1 j.2.1) fun j => Network.inRow (n j.1))
    (short : ∀ i x l, (R i x).Occurs l → l.length ≤ n i) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ i, ∃ κ, (∀ x l, (R i x).Occurs l → FitsIn (n i) κ l) ∧
      UniformIn 𝒢 s.det C i.r i.β i.p (a i * listSize i.r (k i) (τ i) (Rsq i) * (i.β + 2) ^ C)
        (listDen i.r (τ i) (Rsq i) * (i.β + 2) ^ C) (R i) (fun l => Common.inCells κ (slots (n i) l))
        {n i * κ} := by
  obtain ⟨hm, -⟩ := poly_given (ok := ok)
  let S i := szNat (kNext (k i) i.r) (i.r + 1) (radius (τ i) (Rsq i) ^ 2)
  have bounds i := szNat_bounds (k := kNext (k i) i.r) (le_min (Nat.succ_pos _) (Nat.succ_pos _)) i.r.succ_pos
    (one_le_pow₀ (n := 2) (one i))
  have hρ : Poly (given ok) fun i => radius (τ i) (Rsq i) ^ 2 := by poly [radius]
  have hk' : PolyU (given ok) fun i => kNext (k i) i.r := by poly [kNext]
  have hS : Poly (given ok) S := poly_szNat hk' hm.un_succ hρ
  have hN := ha.nat_mul ((Poly.listDen hm.toPoly hτ hR).nat_mul hS)
  obtain ⟨s, C, uniform⟩ := exists_uniformIn_slots words (R := R) (h.mono
    (fun i => Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.floor_le_of_le (bounds i).1))) h.space
    fun _ => le_rfl) short hN (fun i => Nat.mul_pos (pos i) (Nat.mul_pos (sqrtUp_pos _) szNat_pos))
    fun i => (Nat.le_mul_of_pos_right _ szNat_pos).trans (Nat.le_mul_of_pos_left _ (pos i))
  refine ⟨s, C + 1, fun i => ?_⟩
  have more : ((a i * (listDen i.r (τ i) (Rsq i) * S i) : ℕ) : ℝ) * (i.β + 2) ^ C ≤
      a i * listSize i.r (k i) (τ i) (Rsq i) * (i.β + 2) ^ (C + 1) := by
    have size := szNat_le_mul (k := kNext (k i) i.r) (le_min (Nat.succ_pos _) (Nat.succ_pos _)) i.r.succ_pos
      (one_le_pow₀ (n := 2) (one i)) (i.one_le.trans i.le)
    calc _ ≤ a i * (listDen i.r (τ i) (Rsq i) * ((i.β + 2) * szK (kNext (k i) i.r) (i.r + 1)
          (radius (τ i) (Rsq i) ^ 2))) * (i.β + 2 : ℝ) ^ C := by push_cast; gcongr
      _ = _ := by rw [listSize]; ring
  have few : listDen i.r (τ i) (Rsq i) + 1 ≤ listDen i.r (τ i) (Rsq i) * (i.β + 2) :=
    (Nat.add_le_add_left (sqrtUp_pos _) _).trans ((mul_two _).ge.trans (Nat.mul_le_mul_left _ (Nat.le_add_left ..)))
  exact (uniform i).imp fun _ => And.imp_right fun written =>
    written.mono C.le_succ more (mod_cast (Nat.mul_le_mul_right _ few).trans_eq (by ring))

attribute [local instance] Four.Sixteenth.printed

/-- Proposition 38.1 (a): one program writes the circuits. -/
theorem sharpList_circuit : ∃ᵈ (s : Tape.Source) (C : ℕ), SharpListCircuit 𝒢 s.det C := by
  let := 𝒢.extra
  have := words.had
  have := Four.Sixteenth.ok_printed words.isPhase16
  let ok (p : UnaryNumber × ℚ × ℚ × ℚ) (β : ℕ) := ListRange β p.1.n p.2.1 p.2.2.2 ∧ Slack β p.2.2.1
  let X (i : Par ok) := SharpData i.r i.β i.p.1.n i.p.2.2.2
  have input : Poly (reading X).all fun j => (j.2.1.G, j.2.1.W, j.2.1.t) := Poly.var.of_enc fun _ => rfl
  obtain ⟨hm, hβ, hp⟩ := poly_given (ok := ok)
  have slack (i : Par ok) : Slack i.β i.p.2.2.1 := i.ok.2
  obtain ⟨circuit, lists⟩ := prop_listDecoder (fine_reading (X := X) fun _ x => x.bits) hm hβ hp.fst hp.snd.fst
    hp.snd.snd.fst hp.snd.snd.snd input.fst input.snd.fst input.snd.snd
    (fun j => j.2.1.input j.1.one_le j.1.le j.1.ok.1.one_le j.1.ok.1.pos j.1.ok.1.bits) (·.ok.1.eps) slack
  obtain ⟨s, C, uniform⟩ := exists_written words (X := X) (a := fun _ => 1)
    (R := fun i x => listDecoder i.β i.p.1.n i.p.2.1 i.p.2.2.1 i.p.2.2.2 x.G x.W x.t)
    (.const 1) hp.fst hp.snd.snd.fst hp.snd.snd.snd (fun _ => le_rfl) (fun i => one_le_radius (slack i))
    (circuit.mono (fun _ => (one_mul _).ge) circuit.space fun _ => le_rfl) fun _ _ _ => length_of_listTrial
  refine ⟨s, C, fun m β k ε τ Rsq hm le hk k_le hε hτ hR bits_ε bits_τ bits_R => ?_⟩
  let i : Par ok := ⟨m, β, (⟨k⟩, ε, τ, Rsq), hm, le, by size [k_le, le, bits_ε, bits_τ, bits_R],
    ⟨hk, hε.1, hR, bits_R⟩, hτ.1, hτ.2, bits_τ⟩
  obtain ⟨κ, fits, written⟩ := uniform i
  refine ⟨κ, by simpa only [Nat.cast_one, one_mul] using written, fun x => ?_⟩
  exact (lists ⟨i, x, trivial⟩).imp_left (listsSet · (fits x))

/-- Proposition 38.1 (b): one program writes the circuits. -/
theorem sharpBall_circuit : ∃ᵈ (s : Tape.Source) (C : ℕ), SharpBallCircuit 𝒢 s.det C := by
  let := 𝒢.extra
  have := words.had
  have := Four.Sixteenth.ok_printed words.isPhase16
  let ok (p : UnaryNumber × ℚ × ℚ) (β : ℕ) := ListRange β p.1.n p.2.1 p.2.2
  let X (i : Par ok) := SharpData i.r i.β i.p.1.n i.p.2.2
  have input : Poly (reading X).all fun j => (j.2.1.G, j.2.1.W, j.2.1.t) := Poly.var.of_enc fun _ => rfl
  obtain ⟨hm, hβ, hp⟩ := poly_given (ok := ok)
  obtain ⟨circuit, lists⟩ := prop_oneDecoder (fine_reading (X := X) fun _ x => x.bits) hm hβ hp.fst hp.snd.fst
    hp.snd.snd input.fst input.snd.fst input.snd.snd
    (fun j => j.2.1.input j.1.one_le j.1.le j.1.ok.one_le j.1.ok.pos j.1.ok.bits) (·.ok.eps)
    fun i => ⟨i.one_le, i.le⟩
  obtain ⟨s, C, uniform⟩ := exists_written words (X := X) (a := fun i => 2 * i.r + 1)
    (R := fun i x => oneDecoder i.β i.p.1.n i.p.2.1 i.p.2.2 x.G x.W x.t) (by poly)
    hp.fst (.tenth hm) hp.snd.snd (fun _ => Nat.succ_pos _) (fun i => one_le_radius (slack_oneBits i.one_le i.le))
    circuit fun _ _ _ => length_of_oneTrial
  refine ⟨s, C, fun m β k ε Rsq hm le hk k_le hε hR bits_ε bits_R => ?_⟩
  let i : Par ok := ⟨m, β, (⟨k⟩, ε, Rsq), hm, le, by size [k_le, le, bits_ε, bits_R], hk, hε.1, hR, bits_R⟩
  obtain ⟨κ, fits, written⟩ := uniform i
  exact ⟨κ, written, fun x => listsSet (lists ⟨i, x, trivial⟩) (fits x)⟩

/-- Proposition 38.2 (a): one program writes the circuits, and one lists their uniform parts. -/
theorem sharpSamples_circuit :
    ∃ᵈ (s : Tape.Source) (L : Tape.Source) (C : ℕ), SharpSamplesCircuit 𝒢 s.det C L.det := by
  let := 𝒢.extra
  have := words.had
  have := Four.Sixteenth.ok_printed words.isPhase16
  obtain ⟨s, L, C, F, written⟩ := exists_writesSampler words sharp_samples (fun _ => Nat.succ_pos _) valid_sharpDraws
  refine ⟨s, L, C + 1, F, fun q β k hm ok bits hk le rank => ?_⟩
  have more : ((leadNat k q.m + 1 : ℕ) : ℝ) * (β + 2) ^ C ≤ T (C + 1) k q.m (β + 2) := by
    rw [T_eq_mul]
    logs [leadNat_le (m := q.m) hk, one_le_T_zero (k := k) (m := q.m)]
  obtain ⟨run, size, qubits, carried, prepares, listed⟩ :=
    written ⟨⟨q.pars hm bits (leafCount_un_le bits le), ok.pos, hk, le⟩, ⟨q.data, ⟨ok, rank⟩, bits⟩, trivial⟩
  exact ⟨run.mono more more fun _ => _root_.id, size.trans more, qubits.trans more, carried, prepares,
    Common.InTurn.mono listed (pow_le_pow_right₀ (by linarith [β.cast_nonneg (α := ℝ)]) C.le_succ)⟩

/-- The same circuits are written from the data alone, with `k - 1` the rank of the Gram matrix modulo `2`. -/
theorem sharpSamples_fromData : ∃ (s : Tape.Source) (C : ℕ), ∀ (q : Sampler.Draw) (k : ℕ), 1 ≤ q.m → IsDraw q →
    1 ≤ k → rankTwo q.G ≤ k - 1 →
    WritesFromData 𝒢 s.det q ((leafCount q + 2) ^ C) (T 0 k q.m 1 * (leafCount q + 2) ^ C) := by
  let := 𝒢.extra
  have := words.had
  have := Four.Sixteenth.ok_printed words.isPhase16
  obtain ⟨s, C, written⟩ := exists_writesFromData words sharp_samples (fun _ => Nat.succ_pos _) valid_sharpDraws
    (k := fun q => UnaryNumber.mk (kForm q.G)) (un_kForm Sampler.rank_draws (Sampler.Draw.poly_G Sampler.poly_draws))
    (fun _ => leafCount_un_le le_rfl kForm_le) (fun q => ⟨q.2.eps_pos, Nat.succ_pos _, kForm_le⟩)
    fun _ v => ⟨v.isDraw, le_rfl⟩
  refine ⟨s, C + 1, fun q k hm ok hk rank => (written ⟨q, ok.valid hm⟩).mono
    (Nat.pow_le_pow_right (Nat.succ_pos _) C.le_succ) ?_⟩
  have lead := (leadNat_le (k := kForm q.G) (m := q.m) (Nat.succ_pos _)).trans
    (T_zero_mono (k' := k) (by unfold kForm; omega))
  have double : ((leadNat (kForm q.G) q.m + 1 : ℕ) : ℝ) ≤ T 0 k q.m 1 * (leafCount q + 2) := by
    push_cast
    nlinarith [one_le_T_zero (k := k) (m := q.m), (leafCount q).cast_nonneg (α := ℝ)]
  rw [pow_succ', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right double (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_two) C)

end QL.Iso
