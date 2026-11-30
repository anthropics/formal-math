/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Prepare.Angle
import QL.Quantum.Stages.Rules.Forms
import QL.Num.ZMod.Basic
public import QL.Ket.Method.Prepare

/-! # States that are prepared qubit by qubit

The method of Grover and Rudolph halves the window, from the highest digit on (P01 Lemma A.11, Step 3); Lemma B.1 of
paper 2 begins with the lowest digit. -/

public section

namespace QL

open Crypto Matrix Ket Real

/-! ## The amplitudes for given angles, lowest digit first -/

/-- The entries after `b` rotations; the qubit `b` is rotated by `θ b r` if the less significant bits are those of
`r`. -/
@[expose] noncomputable def amps (θ : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | b + 1, r => if r < 2 ^ b then cos (θ b r) * amps θ b r else sin (θ b (r - 2 ^ b)) * amps θ b (r - 2 ^ b)

private theorem sum_succ (f : ℕ → ℝ) (b : ℕ) :
    ∑ r ∈ Finset.range (2 ^ (b + 1)), f r = ∑ r ∈ Finset.range (2 ^ b), (f r + f (2 ^ b + r)) := by
  rw [pow_succ, mul_two, Finset.sum_range_add, Finset.sum_add_distrib]

theorem sum_amps_sq (θ : ℕ → ℕ → ℝ) (b : ℕ) : ∑ r ∈ Finset.range (2 ^ b), amps θ b r ^ 2 = 1 := by
  induction b with
  | zero => simp [amps]
  | succ b ih =>
    rw [sum_succ, ← ih]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [amps, Finset.mem_range.1 hr, ite_true, add_lt_iff_neg_left, not_lt_zero, ite_false, add_tsub_cancel_left]
    linear_combination amps θ b r ^ 2 * cos_sq_add_sin_sq (θ b r)

/-- The errors of the angles add up. -/
theorem sum_amps_sub_sq_le {θ θ' : ℕ → ℕ → ℝ} {ε : ℝ} {l : ℕ} (h : ∀ b < l, ∀ r < 2 ^ b, |θ b r - θ' b r| ≤ ε) :
    ∑ r ∈ Finset.range (2 ^ l), (amps θ l r - amps θ' l r) ^ 2 ≤ l * ε ^ 2 := by
  induction l with
  | zero => simp [amps]
  | succ b ih =>
    have key r (hr : r ∈ Finset.range (2 ^ b)) : (amps θ (b + 1) r - amps θ' (b + 1) r) ^ 2 +
        (amps θ (b + 1) (2 ^ b + r) - amps θ' (b + 1) (2 ^ b + r)) ^ 2 ≤
        (amps θ b r - amps θ' b r) ^ 2 + ε ^ 2 / 2 * (amps θ b r ^ 2 + amps θ' b r ^ 2) := by
      simp only [amps, Finset.mem_range.1 hr, ite_true, add_lt_iff_neg_left, not_lt_zero, ite_false,
        add_tsub_cancel_left]
      have near := abs_le.1 (h b b.lt_succ_self r (Finset.mem_range.1 hr))
      have cos_near : 1 - cos (θ b r - θ' b r) ≤ ε ^ 2 / 2 := by
        linarith [sq_le_sq' near.1 near.2, one_sub_sq_div_two_le_cos (x := θ b r - θ' b r)]
      generalize amps θ b r = A, amps θ' b r = B
      calc _ = (A - B) ^ 2 + 2 * A * B * (1 - cos (θ b r - θ' b r)) := by
            rw [cos_sub]
            linear_combination A ^ 2 * cos_sq_add_sin_sq (θ b r) + B ^ 2 * cos_sq_add_sin_sq (θ' b r)
        _ ≤ (A - B) ^ 2 + (A ^ 2 + B ^ 2) * (ε ^ 2 / 2) := by
            gcongr _ + ?_
            exact mul_le_mul (two_mul_le_add_sq A B) cos_near (sub_nonneg.2 (cos_le_one _)) (by positivity)
        _ = _ := by ring
    rw [sum_succ]
    refine (Finset.sum_le_sum key).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, sum_amps_sq, sum_amps_sq]
    have := ih fun c hc => h c (by omega)
    push_cast
    linarith

/-- The angles split the weight `f b r` of a residue class modulo `2^b` among its two halves. -/
theorem amps_mul_sqrt {θ f : ℕ → ℕ → ℝ} {l : ℕ} (h : ∀ b < l, ∀ r < 2 ^ b,
    cos (θ b r) * √(f b r) = √(f (b + 1) r) ∧ sin (θ b r) * √(f b r) = √(f (b + 1) (r + 2 ^ b))) {r : ℕ}
    (hr : r < 2 ^ l) : amps θ l r * √(f 0 0) = √(f l r) := by
  induction l generalizing r with
  | zero => rw [Nat.lt_one_iff.1 hr, amps, one_mul]
  | succ b ih =>
    replace ih := @ih fun c hc => h c (by omega)
    rw [amps]
    split_ifs with lt
    · rw [mul_assoc, ih lt, (h b b.lt_succ_self r lt).1]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 lt)
      rw [add_tsub_cancel_right, mul_assoc, ih (by omega), (h b b.lt_succ_self r (by omega)).2]

private theorem amps_mod (θ : ℕ → ℕ → ℝ) (l r : ℕ) : amps θ l (r % 2 ^ l) =
    ∏ b ∈ .range l, if r / 2 ^ b % 2 = 0 then cos (θ b (r % 2 ^ b)) else sin (θ b (r % 2 ^ b)) := by
  induction l with
  | zero => rfl
  | succ b ih =>
    have := Nat.mod_lt r (Nat.two_pow_pos b)
    rw [Finset.prod_range_succ, ← ih, Nat.mod_pow_succ, amps, mul_comm (amps ..)]
    obtain e | e := Nat.mod_two_eq_zero_or_one (r / 2 ^ b) <;> simp [e, this]

/-- The qubits `σ 0, σ 1, …` are rotated in turn, each by an angle that depends on the qubits rotated before it. -/
private theorem prodRev_rotBy_mulVec {g : ℕ} (σ : Equiv.Perm (Fin g)) {θ : Fin g → Bits g → ℝ}
    (dep : ∀ x i j, σ.symm j ≤ σ.symm i → θ j (Function.update x i 0) = θ j x) :
    prodRev (fun b => (ctl fun x : {x : Bits g // x (σ b) = 0} => ByBits.rotBy (θ (σ b) x.1)).submatrix
      (split (σ b)) (split (σ b))) *ᵥ ket 0 =
      fun x : Bits g => ((∏ b, if x.val / 2 ^ b.1 % 2 = 0 then cos (θ b x) else sin (θ b x) : ℝ) : ℂ) := by
  have := prodRev_mulVec_ket σ (e := fun x : Bits g => x)
    (V := fun b => (ctl fun x : {x : Bits g // x b = 0} => ByBits.rotBy (θ b x.1)).submatrix (split b) (split b))
    (a := fun x b => ByBits.rotBy (θ b x) (x b) 0)
    (fun x i j h => by rw [dep x i j h.le, Function.update_of_ne fun e => h.ne (congrArg _ e)]) fun i φ h => by
      rw [funMatrix_id, one_mulVec, one_mulVec, ctl_split_mulVec _ fun x hx => (h x hx).1]
      exact funext fun x => by rw [← dep x i i le_rfl]; rfl
  refine this.trans (funext fun x => ?_)
  rw [funMatrix_id, one_mulVec, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  obtain u | u := ZMod.two_cases (x b) <;> simp [← Bits.val_apply, u, rot, ZMod.val_one]

private theorem val_update_div {g : ℕ} (x : Bits g) {i : Fin g} {c : ℕ} (h : i < c) :
    Bits.val (Function.update x i 0) / 2 ^ c = x.val / 2 ^ c := Nat.eq_of_testBit_eq fun b => by
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  rcases lt_or_ge (b + c) g with e | e
  · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq (x := x.val), ← Bits.val_apply x ⟨_, e⟩,
      ← Bits.val_apply _ ⟨_, e⟩, Function.update_of_ne (Fin.ne_of_val_ne (by simp only; omega))]
  · simp [Nat.testBit_lt_two_pow ((Bits.val_lt _).trans_le (Nat.pow_le_pow_right two_pos e))]

/-! ## The circuits -/

/-- The probability of the right half of the `r`-th window of length `2^(d + 1)`, if `f d r` is the weight of the
`r`-th window of length `2^d`; it is `0` if the denominator is `0`. -/
@[expose] def groverProb (f : ℕ → ℕ → ℚ) (d r : ℕ) : ℚ := f d (2 * r + 1) / f (d + 1) r

namespace ByBits

variable (q g : ℕ) (p : ℕ → ℕ → ℚ)

/-- For `d = g - 1, …, 0`: the qubit `d` is set with probability `p d r`, where `r` is the content of the higher
qubits; the angles are computed. -/
@[expose] noncomputable def qubitwise : Apx (Bits g) (Bits g) Spare :=
  .prod fun b => (rotTo q fun x : {x : Bits g // x b.rev = 0} =>
    p b.rev (Bits.val x.1 / 2 ^ (b.rev.1 + 1))).conj (split b.rev)

/-- The text of A.11, Step 3. -/
theorem mat_qubitByQubit (f : ℕ → ℕ → ℚ) : (qubitByQubit q g f).mat = (qubitwise q g (groverProb f)).op := by
  simp only [qubitByQubit, Staged.mat_rounds, Staged.mat_tidy, Staged.mat_through, Staged.mat_onSnd,
    Staged.mat_given, qubitwise, Apx.prod, Apx.conj, ← mat_rotation, groverProb]
  refine congrArg prodRev (funext fun b => ?_)
  ext
  simp [Ket.ctl, split, Subtype.ext_iff]

theorem good_qubitwise : (qubitwise q g p).Good (g * (16 / 2 ^ q)) :=
  .prod fun _ => (good_rotTo ..).conj _

private theorem ideal_qubitwise_mulVec : (qubitwise q g p).ideal *ᵥ ket 0 = fun x : Bits g =>
    ((∏ d ∈ .range g, if x.val / 2 ^ d % 2 = 0 then cos (angleOf (p d (x.val / 2 ^ (d + 1))))
      else sin (angleOf (p d (x.val / 2 ^ (d + 1)))) : ℝ) : ℂ) := by
  simp only [Finset.prod_range]
  exact prodRev_rotBy_mulVec Fin.revPerm (θ := fun d x => angleOf (p d (x.val / 2 ^ (d.1 + 1))))
    fun x i j h => by rw [val_update_div x (Nat.lt_succ_of_le (Fin.rev_le_rev.1 h))]

/-- The amplitudes are nonnegative. -/
theorem root_born_qubitwise :
    squareRootState (born ((qubitwise q g p).ideal *ᵥ ket 0)) = (qubitwise q g p).ideal *ᵥ ket 0 := by
  have unit := (Quantum.nsq_mulVec_of_isometry _ (good_qubitwise q g p).ideal _).trans (nsq_ket 0)
  funext x
  have sin_nonneg (p : ℚ) : 0 ≤ sin (angleOf p) := sin_nonneg_of_nonneg_of_le_pi (arcsin_nonneg.2 (sqrt_nonneg _))
    ((arcsin_le_pi_div_two _).trans (half_le_self pi_pos.le))
  have nonneg : 0 ≤ ∏ d ∈ .range g, if x.val / 2 ^ d % 2 = 0 then cos (angleOf (p d (x.val / 2 ^ (d + 1))))
      else sin (angleOf (p d (x.val / 2 ^ (d + 1)))) :=
    Finset.prod_nonneg fun _ _ => ite_nonneg (cos_arcsin_nonneg _) (sin_nonneg _)
  rw [squareRootState, born_real unit, ideal_qubitwise_mulVec, Complex.norm_of_nonneg nonneg, sqrt_sq nonneg]

/-- For `b = 0, 1, …`: the qubit `b` is rotated by `θ b r`, where `r` is the content of the lower qubits. -/
theorem prodRev_lower_mulVec (θ : ℕ → ℕ → ℝ) :
    prodRev (fun b => (ctl fun x : {x : Bits g // x b = 0} => rotBy (θ b (Bits.val x.1 % 2 ^ b.1))).submatrix
      (split b) (split b)) *ᵥ ket 0 = fun x : Bits g => (amps θ g x.val : ℂ) := by
  refine (prodRev_rotBy_mulVec 1 (θ := fun b x => θ b (x.val % 2 ^ b.1)) fun x i j (h : j ≤ i) => ?_).trans
    (funext fun x => ?_)
  · rw [Bits.val_mod_congr (y := x) fun b hb => Function.update_of_ne (by omega) ..]
  · rw [← congrArg (amps θ g) (Nat.mod_eq_of_lt x.val_lt), amps_mod, Finset.prod_range]

end ByBits

/-- The context in which the angle of the rotation `b` is computed from the content `r` of the qubits before. -/
abbrev QCtx.lower (Q : QCtx) (g : Q.par.ι → ℕ) : Ctx := (Q.round g).all.ext (fun _ => ℕ) fun p r => r < 2 ^ p.2.1.n

theorem ByBits.stg_qubitByQubit [Extra] {Q : QCtx} {q g : Q.par.ι → ℕ} {rev : Prop} (hQ : Q.Ok)
    (hq : PolyU Q.par q) (hg : PolyU Q.par g) {f : Q.all.ι → ℕ → ℕ → ℚ} (hf : Poly (Q.lower g) fun x =>
      (f x.1.1 (g (Q.π x.1.1) - (x.1.2.1.n + 1)) (2 * x.2.1 + 1),
        f x.1.1 (g (Q.π x.1.1) - (x.1.2.1.n + 1) + 1) x.2.1)) :
    QStg Q rev ⊤ ⊤ fun i => qubitByQubit (q (Q.π i)) (g (Q.π i)) (f i) := by
  have hb : PolyU (Q.round g).all fun p => p.2.1.n := .var
  have high : PolyU (Q.round g).all fun p => g (Q.π p.1) - (p.2.1.n + 1) + 1 :=
    ((hQ.poly hg).weaken.un_sub hb.un_succ).un_succ
  have rest : (Q.round g).Occ (fun p => Bits (g (Q.π p.1))) fun p x => x (Fin.rev ⟨p.2.1.n, p.2.2⟩) = 0 := by staged
  have ok := (hQ.round g).ext rest.small
  have higher := (Poly.var (α := fun p : (Q.round g).all.ι => Bits (g (Q.π p.1)))
    (P := fun p x => x (Fin.rev ⟨p.2.1.n, p.2.2⟩) = 0)).bits_val.nat_div ((Poly.const 2).nat_pow high.weaken)
  have sums := hf.feed (f := fun (x : (Q.round g).all.ι) r =>
      (f x.1 (g (Q.π x.1) - (x.2.1.n + 1)) (2 * r + 1), f x.1 (g (Q.π x.1) - (x.2.1.n + 1) + 1) r))
    Ctx.Le.refl.ext higher fun x => Nat.div_lt_of_lt_mul <| by
      rw [← pow_add]
      exact (Bits.val_lt _).trans_le (Nat.pow_le_pow_right two_pos (by have := x.1.2.2; simp only; omega))
  have held := ok.ext sums.small
  exact .rounds hQ hg (by staged) (.tidy (.through (by staged) (.onSnd (P := ⊤) (P' := ⊤) (hQ.round g) rest
    (.given_share ok sums fun sums =>
      stg_rotation held hq.weaken (poly_turnsOf (held.poly hq.un_succ.weaken) (sums.fst.rat_div sums.snd))))))

/-! ## The method of Grover and Rudolph -/

/-- The rotations of [GR02]: each halves the window. -/
@[expose] noncomputable def halving (q g : ℕ) (f : ℕ → ℕ → ℚ) : Apx (Bits g) (Bits g) Spare :=
  ByBits.qubitwise q g (groverProb f)

section
variable {q g d r : ℕ} {f : ℕ → ℕ → ℚ}

/-- Proof of A.11, Step 3: if the denominator is `0`, the angle is `0`. -/
theorem angleOf_groverProb (h : f (d + 1) r = 0) : ByBits.angleOf (groverProb f d r) = 0 := by
  simp [ByBits.angleOf, groverProb, h]

private theorem angleOf_split {s s' : ℚ} (h : 0 ≤ s) (h' : 0 ≤ s') (sum_pos : 0 < s + s') :
    cos (ByBits.angleOf (s' / (s + s'))) * √(s + s' : ℚ) = √s ∧
      sin (ByBits.angleOf (s' / (s + s'))) * √(s + s' : ℚ) = √s' := by
  have pos : (0 : ℝ) < s + s' := mod_cast sum_pos
  have le : (s' / (s + s') : ℝ) ≤ 1 := (div_le_one pos).2 (le_add_of_nonneg_left (mod_cast h))
  have compl : (1 - s' / (s + s') : ℝ) = s / (s + s') := by field_simp; ring
  rw [ByBits.angleOf]
  push_cast
  rw [cos_arcsin, sin_arcsin (neg_one_lt_zero.le.trans (sqrt_nonneg _)) (sqrt_le_one.2 le),
    sq_sqrt (by positivity), compl, ← sqrt_mul (by positivity), ← sqrt_mul (by positivity), div_mul_cancel₀ _ pos.ne',
    div_mul_cancel₀ _ pos.ne']
  exact ⟨rfl, rfl⟩

variable (nonneg : ∀ d r, 0 ≤ f d r) (halves : ∀ d r, f (d + 1) r = f d (2 * r) + f d (2 * r + 1))
include nonneg halves

/-- The rotation of the digit `d` splits the amplitude of a window among its two halves. -/
private theorem amplitude_split (t : ℕ) :
    (if t / 2 ^ d % 2 = 0 then cos (ByBits.angleOf (groverProb f d (t / 2 ^ (d + 1))))
      else sin (ByBits.angleOf (groverProb f d (t / 2 ^ (d + 1))))) * √(f (d + 1) (t / 2 ^ (d + 1))) =
      √(f d (t / 2 ^ d)) := by
  have split (r) : cos (ByBits.angleOf (groverProb f d r)) * √(f (d + 1) r) = √(f d (2 * r)) ∧
      sin (ByBits.angleOf (groverProb f d r)) * √(f (d + 1) r) = √(f d (2 * r + 1)) := by
    obtain empty | pos := (nonneg (d + 1) r).eq_or_lt
    · obtain ⟨left, right⟩ := (add_eq_zero_iff_of_nonneg (nonneg ..) (nonneg ..)).1 ((halves d r).symm.trans empty.symm)
      rw [angleOf_groverProb empty.symm, cos_zero, sin_zero, ← empty, left, right]
      simp
    · have both := angleOf_split (nonneg d (2 * r)) (nonneg d (2 * r + 1)) (pos.trans_eq (halves d r))
      rwa [← halves, ← groverProb] at both
  obtain ⟨left, right⟩ := split (t / 2 ^ (d + 1))
  have halve : t / 2 ^ (d + 1) = t / 2 ^ d / 2 := by rw [Nat.div_div_eq_div_mul, pow_succ]
  split_ifs with even
  · rw [left, show 2 * (t / 2 ^ (d + 1)) = t / 2 ^ d by omega]
  · rw [right, show 2 * (t / 2 ^ (d + 1)) + 1 = t / 2 ^ d by omega]

/-- The rotations by the exact angles prepare the state. -/
private theorem ideal_halving_mulVec (pos : 0 < f g 0) :
    (halving q g f).ideal *ᵥ ket 0 = fun x : Bits g => ((√((f 0 x.val / f g 0 : ℚ) : ℝ) : ℝ) : ℂ) := by
  rw [halving, ByBits.ideal_qubitwise_mulVec]
  funext x
  have telescope (l : ℕ) : (∏ d ∈ .range l, if x.val / 2 ^ d % 2 = 0 then
      cos (ByBits.angleOf (groverProb f d (x.val / 2 ^ (d + 1))))
      else sin (ByBits.angleOf (groverProb f d (x.val / 2 ^ (d + 1))))) * √(f l (x.val / 2 ^ l)) = √(f 0 x.val) := by
    induction l with
    | zero => simp
    | succ l ih => rw [Finset.prod_range_succ, mul_assoc, amplitude_split nonneg halves, ih]
  rw [Rat.cast_div, sqrt_div (mod_cast nonneg ..), ← telescope g, Nat.div_eq_of_lt x.val_lt,
    mul_div_cancel_right₀ _ (sqrt_pos.2 (mod_cast pos)).ne']

end

/-- It suffices to compute the weights `f d r` of the windows below `2^g`. -/
private theorem Poly.halves {Q : QCtx} {g : Q.par.ι → ℕ} (hQ : Q.Ok) (hg : PolyU Q.par g)
    {f : Q.all.ι → ℕ → ℕ → ℚ} (hf : ∀ {b d r : (Q.lower g).ι → ℕ}, PolyU _ b → PolyU _ d → Poly _ r →
      (∀ x, b x + d x = g (Q.π x.1.1)) → (∀ x, r x < 2 ^ b x) → Poly (Q.lower g) fun x => f x.1.1 (d x) (r x)) :
    Poly (Q.lower g) fun x => (f x.1.1 (g (Q.π x.1.1) - (x.1.2.1.n + 1)) (2 * x.2.1 + 1),
      f x.1.1 (g (Q.π x.1.1) - (x.1.2.1.n + 1) + 1) x.2.1) := by
  have hb : PolyU (Q.lower g) fun x => x.1.2.1.n := (show PolyU (Q.round g).all fun p => p.2.1.n from .var).weaken
  have hd := (hQ.poly hg).weaken.weaken.un_sub hb.un_succ
  refine (hf hb.un_succ hd ((Poly.const 2).nat_mul .var).nat_succ (fun x => ?_) fun x => ?_).mk
    (hf hb hd.un_succ .var (fun x => ?_) fun x => x.2.2)
  all_goals
    have := x.1.2.2
    have := x.2.2
    omega

/-! ## Given rational squared amplitudes -/

/-- The rotations for the weights `ω`. -/
@[expose]
noncomputable def grover (q g : ℕ) (ω : ℕ → ℚ) : Apx (Bits g) (Bits g) Spare := halving q g (partialSum ω)

theorem good_grover (q g : ℕ) (ω : ℕ → ℚ) : (grover q g ω).Good (g * (16 / 2 ^ q)) := ByBits.good_qubitwise ..

private theorem partialSum_succ (ω : ℕ → ℚ) (d r : ℕ) :
    partialSum ω (d + 1) r = partialSum ω d (2 * r) + partialSum ω d (2 * r + 1) := by
  rw [partialSum, Nat.two_pow_succ, Finset.sum_range_add]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => congrArg ω (by ring)

/-- Proof of A.11, Step 3: the rotations by the exact angles prepare the state. -/
theorem ideal_grover_mulVec {q g : ℕ} {ω : ℕ → ℚ} (h : ∀ t, 0 ≤ ω t) (pos : 0 < ∑ t ∈ Finset.range (2 ^ g), ω t) :
    (grover q g ω).ideal *ᵥ ket 0 =
      fun x : Bits g => ((√((ω x.val / ∑ t ∈ Finset.range (2 ^ g), ω t : ℚ) : ℝ) : ℝ) : ℂ) := by
  have whole : partialSum ω g 0 = ∑ t ∈ Finset.range (2 ^ g), ω t := by simp [partialSum]
  have nonneg d r : 0 ≤ partialSum ω d r := Finset.sum_nonneg fun _ _ => h _
  rw [grover, ideal_halving_mulVec nonneg (partialSum_succ ω) (whole ▸ pos)]
  simp [partialSum]

theorem Poly.partialSum {Γ : Ctx} {d r : Γ.ι → ℕ} {ω : Γ.ι → ℕ → ℚ} (hd : PolyU Γ fun i => 2 ^ d i)
    (hω : Poly (Γ.ext (fun _ => ℕ) fun i u => u < 2 ^ d i) fun p => ω p.1 (r p.1 * 2 ^ d p.1 + p.2.1)) :
    Poly Γ fun i => partialSum (ω i) (d i) (r i) := by
  have hl := list_map_small (f := fun i u => ω i (r i * 2 ^ d i + u)) (list_range hd)
    (hd.bd.of_le (by simp)) ((Small.nat_le hd.toPoly).mono fun _ _ h => (List.mem_range.1 h).le)
    (hω.extMono fun _ _ => List.mem_range.1)
  refine (foldl_of_length (f := fun _ => (· + ·)) hl (hd.bd.of_le (by simp)) (const 0) (var.fst.rat_add var.snd)
    (.htOn (const 1) ((PBd.length hl).add hl.leafCount) fun _ => ((HtOn.list _).sum _).mono fun _ ⟨u, _, e, h⟩ =>
      ⟨u, le_trans (by simp [e]) Nat.lt_two_pow_self.le, by simp +contextual [e],
        h.trans List.sum_eq_foldl.symm⟩)).congr fun _ => ?_
  rw [← List.sum_eq_foldl, QL.partialSum]; rfl

/-- The `r`-th window of length `2^d` lies below `2^g` if `r < 2^(g - d)`. -/
private theorem window_lt {b d g r u : ℕ} (h : b + d = g) (hr : r < 2 ^ b) (hu : u < 2 ^ d) : r * 2 ^ d + u < 2 ^ g :=
  by rw [← h, pow_add, mul_comm r]; exact Nat.mul_add_lt_mul_of_lt_of_lt hr hu

/-- The rotations for weights on polynomially many basis states. -/
theorem QStg.grover [Extra] {Q : QCtx} {rev : Prop} {q g : Q.par.ι → ℕ} (hQ : Q.Ok) (hq : PolyU Q.par q)
    (hg : PolyU Q.par fun i => 2 ^ g i) {ω : Q.all.ι → ℕ → ℚ}
    (hω : Poly (Q.all.ext (fun _ => ℕ) fun j t => t < 2 ^ g (Q.π j)) fun p => ω p.1 p.2.1) :
    QStg Q rev ⊤ ⊤ fun j => ByBits.qubitByQubit (q (Q.π j)) (g (Q.π j)) (partialSum (ω j)) := by
  have hg' : PolyU Q.par g :=
    (hg.toPoly.un_size.un_sub (.const (UnaryNumber.mk 1))).congr fun _ => by simp [Nat.size_pow]
  refine ByBits.stg_qubitByQubit hQ hq hg'
    (.halves hQ hg' (f := fun j => partialSum (ω j)) fun _ hd hr add lt => ?_)
  have len := (Poly.const 2).nat_pow hd
  exact .partialSum (.of_le len (hQ.poly hg).weaken⁺ fun x => Nat.pow_le_pow_right two_pos (by have := add x; omega))
    (hω.feed (f := ω) Ctx.Le.refl.ext⁺ ((hr.nat_mul len).weaken.nat_add .var)
      fun p => window_lt (add p.1) (lt p.1) p.2.2)

/-! ## Given sums of the weights over intervals -/

/-- The weight of the `r`-th window of length `2^d`, if that of `t` is `F (t + 1) - F t`. -/
@[expose] def intervalSum (F : ℕ → ℚ) (d r : ℕ) : ℚ := F ((r + 1) * 2 ^ d) - F (r * 2 ^ d)

/-- The rotations for the weights `F (t + 1) - F t`. -/
@[expose]
noncomputable def bisection (q g : ℕ) (F : ℕ → ℚ) : Apx (Bits g) (Bits g) Spare := halving q g (intervalSum F)

theorem good_bisection (q g : ℕ) (F : ℕ → ℚ) : (bisection q g F).Good (g * (16 / 2 ^ q)) := ByBits.good_qubitwise ..

theorem ideal_bisection_mulVec {q g : ℕ} {F : ℕ → ℚ} (mono : Monotone F) (pos : F 0 < F (2 ^ g)) :
    (bisection q g F).ideal *ᵥ ket 0 =
      fun x : Bits g => ((√(((F (x.val + 1) - F x.val) / (F (2 ^ g) - F 0) : ℚ) : ℝ) : ℝ) : ℂ) := by
  have halves d r : intervalSum F (d + 1) r = intervalSum F d (2 * r) + intervalSum F d (2 * r + 1) := by
    simp only [intervalSum]
    ring_nf
  have nonneg d r : 0 ≤ intervalSum F d r := sub_nonneg.2 (mono (by gcongr; omega))
  rw [bisection, ideal_halving_mulVec nonneg halves (by simpa [intervalSum] using pos)]
  simp [intervalSum]

theorem QStg.bisection [Extra] {Q : QCtx} {rev : Prop} {q g : Q.par.ι → ℕ} (hQ : Q.Ok) (hq : PolyU Q.par q)
    (hg : PolyU Q.par g) {F : Q.all.ι → ℕ → ℚ} (hF : Poly (Q.on fun _ => ℕ) fun p => F p.1 p.2.1) :
    QStg Q rev ⊤ ⊤ fun j => ByBits.qubitByQubit (q (Q.π j)) (g (Q.π j)) (intervalSum (F j)) := by
  have value {t : (Q.lower g).ι → ℕ} (ht : Poly _ t) : Poly (Q.lower g) fun x => F x.1.1 (t x) :=
    hF.feed (f := F) Ctx.Le.refl.ext⁺ ht fun _ => trivial
  refine ByBits.stg_qubitByQubit hQ hq hg
    (.halves hQ hg (f := fun j => intervalSum (F j)) fun _ hd hr _ _ => ?_)
  have len := (Poly.const 2).nat_pow hd
  poly [intervalSum]

end QL
