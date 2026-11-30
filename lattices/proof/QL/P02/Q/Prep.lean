/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Q.StepBase
public import QL.P02.Q.Draw
public import QL.P02.Q.Prep.Amp
public import QL.P02.QTurns
import QL.Algo.Draw.Klein.Rules
import QL.Quantum.Built.Prepare.KleinOp
import QL.Algo.Lattice.Basis.ListsPoly
import QL.Quantum.Stages.Rules.Forms
import QL.Num.Logs.Basic
public import QL.Text.Alg.Course.Meets
import QL.Num.ZMod.Basic

/-! # Paper 2, Lemma B.1: Gaussian states -/

public section

/-! ## Paper 2, Lemma B.1: the circuit -/

namespace QL.P02.Prep

open Crypto Matrix Ket Staged

variable {N k w m n l : ℕ} {q a c : ℚ}

/-! ### The integers of the interval -/

private theorem low_add (hl : l ≤ w) (y : ZMod (2 ^ w)) (d : ℤ) :
    ((y + (d : ZMod _)).val : ℤ) % 2 ^ l = (y.val + d) % 2 ^ l := by
  have cast : y + (d : ZMod _) = ((y.val + d : ℤ) : ZMod _) := by
    rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [cast, ZMod.val_intCast, Int.emod_emod_of_dvd _ (mod_cast pow_dvd_pow 2 hl)]

private theorem low_lift (hl : l ≤ w) (y : ZMod (2 ^ w)) : ((lift l c y).val : ℤ) % 2 ^ l = y.val % 2 ^ l := by
  rw [lift, low_add hl]
  generalize (y.val : ℤ) = v
  rw [show ∀ u, v + (start l c + u - v % 2 ^ l) = v + start l c - v % 2 ^ l + u from fun _ => by ring,
    Int.add_emod_emod, show v + start l c - v % 2 ^ l + (v % 2 ^ l - start l c) = v by ring]

/-- The inverse of `lift`. -/
@[expose] def unlift (l : ℕ) (c : ℚ) (y : ZMod (2 ^ w)) : ZMod (2 ^ w) :=
  y - (start l c + (y.val % 2 ^ l - start l c) % 2 ^ l - y.val % 2 ^ l : ℤ)

theorem unlift_lift (hl : l ≤ w) (y : ZMod (2 ^ w)) : unlift l c (lift l c y) = y := by
  rw [unlift, low_lift hl, lift, add_sub_cancel_right]

theorem lift_injective (hl : l ≤ w) : (lift (w := w) l c).Injective := Function.LeftInverse.injective (unlift_lift hl)

private theorem lift_unlift (hl : l ≤ w) (y : ZMod (2 ^ w)) : lift l c (unlift l c y) = y :=
  have onto := Finite.surjective_of_injective (lift_injective hl)
  Function.LeftInverse.rightInverse_of_surjective (unlift_lift hl) onto y

/-- The integer that `lift y` stands for lies in the interval iff the higher bits of `y` are zero. -/
private theorem line_lift (hl : l ≤ w) (Θ) (y : ZMod (2 ^ w))
    (small : ∀ t, 0 ≤ t - start l c → t - start l c < 2 ^ l → 2 * |t| < 2 ^ w) :
    line Θ l c (lift l c y).valMinAbs = if y.val < 2 ^ l then amps (Θ (-c)) l y.val else 0 := by
  have pos : (0 : ℤ) < 2 ^ l := by positivity
  set t := start l c + (y.val % 2 ^ l - start l c) % 2 ^ l with ht
  have mem : 0 ≤ t - start l c ∧ t - start l c < 2 ^ l := by
    rw [ht, add_sub_cancel_left]
    exact ⟨Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos⟩
  split_ifs with h
  · have low : (y.val : ℤ) % 2 ^ l = y.val := Int.emod_eq_of_lt y.val.cast_nonneg (mod_cast h)
    have value : lift l c y = t := by
      rw [lift, ← ht, low, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel]
    rw [value, ZMod.valMinAbs_intCast (small t mem.1 mem.2) le_rfl, line, ite_eq_left mem, ht, Int.add_emod_emod,
      add_sub_cancel, Int.emod_emod, low, Int.toNat_natCast]
  · refine ite_eq_right fun inside => h ?_
    have low : (lift l c y).valMinAbs % 2 ^ l = y.val % 2 ^ l := by
      rw [← low_lift (c := c) hl, ← zero_add (lift l c y), ← (lift l c y).coe_valMinAbs, low_add hl]
      simp
    have same : (lift l c y).valMinAbs = t := by
      rw [ht, ← low, Int.emod_sub_emod, Int.emod_eq_of_lt inside.1 inside.2, add_sub_cancel]
    have value : y = ((y.val % 2 ^ l : ℕ) : ZMod _) := by
      have := (lift l c y).coe_valMinAbs
      rw [same, lift, ← ht, Int.cast_sub] at this
      rw [← Int.cast_natCast, Int.natCast_mod, Nat.cast_pow, Nat.cast_two]
      linear_combination -this
    rw [value, ZMod.val_natCast]
    exact (Nat.mod_le ..).trans_lt (Nat.mod_lt _ (Nat.two_pow_pos _))

/-! ### The operators -/

private theorem div_lt (hl : l ≤ w) (y : ZMod (2 ^ w)) : y.val / 2 ^ l < 2 ^ (w - l) := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.sub_add_cancel hl]
  exact y.val_lt

private theorem val_join (hl : l ≤ w) {h : ℕ} (lt : h < 2 ^ (w - l)) (x : Bits l) :
    ((h * 2 ^ l + x.val : ℕ) : ZMod (2 ^ w)).val = h * 2 ^ l + x.val := by
  refine ZMod.val_cast_of_lt ((Nat.add_lt_add_left x.val_lt _).trans_le ?_)
  rw [← Nat.succ_mul, ← Nat.sub_add_cancel hl, pow_add]
  gcongr
  exact lt

private theorem join_low (y : ZMod (2 ^ w)) :
    ((y.val / 2 ^ l * 2 ^ l + (Bits.ofNat l y.val).val : ℕ) : ZMod (2 ^ w)) = y := by
  rw [Bits.val_ofNat, Nat.div_add_mod', ZMod.natCast_zmod_val]

private theorem low_join {h : ℕ} (x : Bits l) :
    (h * 2 ^ l + x.val) / 2 ^ l = h ∧ Bits.ofNat l (h * 2 ^ l + x.val) = x := by
  refine ⟨by rw [add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt x.val_lt, zero_add], ?_⟩
  refine (funext fun b => ?_).trans x.ofNat_val
  rw [Bits.ofNat, Bits.ofNat, mul_comm, Nat.testBit_two_pow_mul_add _ x.val_lt, ite_eq_left b.2]

variable [Turns]

/-- One dimension. -/
@[expose] noncomputable def lineOp (N k n : ℕ) (q a : ℚ) : Apx (Bits (depth n q)) (Bits (depth n q)) (Dial (k + 5)) :=
  .prod fun b => (Apx.ctl fun x : {x : Bits (depth n q) // x b = 0} =>
    turnOp N (angleBits n k q a b (Bits.val x.1 % 2 ^ b.1))).conj (split b)

theorem mat_lineCircuit :
    (lineCircuit N k n q a).mat = turnPhase N (k + 5) ^ depth n q • (lineOp N k n q a).op := by
  simp only [lineCircuit, mat_rounds, mat_tidy, mat_through, mat_onSnd, mat_turnBy, Ket.ctl_smul, submatrix_smul,
    Pi.smul_apply, prodRev_smul, Finset.prod_const, Finset.card_fin, lineOp, Apx.prod]
  refine congrArg (_ • prodRev ·) (funext fun b => ?_)
  ext
  simp [Apx.conj, Apx.ctl, Ket.ctl, split, Subtype.ext_iff]

theorem good_lineOp : (lineOp N k n q a).Good (depth n q * ((k + 5 : ℕ) * Turns.rotError N)) :=
  have nonneg := mul_nonneg (k + 5).cast_nonneg (Turns.rotError_nonneg N)
  .prod fun _ => (Apx.Good.ctl nonneg fun _ => good_turnOp ..).conj _

theorem ideal_lineOp :
    (lineOp N k n q a).ideal *ᵥ ket 0 = fun x => (amps (computed n k q a) (depth n q) x.val : ℂ) := by
  simp only [lineOp, Apx.prod, Apx.conj, Apx.ctl, turnOp, Apx.inside, rotBy_angleBits]
  exact ByBits.prodRev_lower_mulVec ..

/-- The operator `X` on the lowest `l` bits. -/
@[expose]
noncomputable def onLow (X : Apx (Bits l) (Bits l) (Dial (k + 5))) : Apx (ZMod (2 ^ w)) (ZMod (2 ^ w)) (Dial (k + 5)) :=
  let low (y : ZMod (2 ^ w) × Dial (k + 5)) := (y.1.val / 2 ^ l, Bits.ofNat l y.1.val, y.2)
  let low₀ (y : ZMod (2 ^ w)) := (y.val / 2 ^ l, Bits.ofNat l y.val)
  ⟨(Ket.ctl fun _ => X.op).submatrix low low, (Ket.ctl fun _ => X.ideal).submatrix low₀ low₀⟩

theorem good_onLow (hl : l ≤ w) {X : Apx (Bits l) (Bits l) (Dial (k + 5))} {ε} (h : X.Good ε) :
    (onLow (w := w) X).Good ε := by
  let e : ZMod (2 ^ w) ≃ Fin (2 ^ (w - l)) × Bits l :=
    ⟨fun y => (⟨_, div_lt hl y⟩, .ofNat l y.val), fun p => (p.1 * 2 ^ l + p.2.val : ℕ), join_low,
      fun p => by simp only [val_join hl p.1.2, low_join]⟩
  convert (Apx.Good.ctl h.nonneg fun _ => h).conj e using 1
  refine congrArg₂ Apx.mk ?_ ?_ <;> ext <;> simp [Apx.ctl, Ket.ctl, e]

variable (N k n) (G : Matrix (Fin m) (Fin m) ℚ) (sq : ℚ) (i : Fin m)

/-- `-aᵢ`, from the registers of the later coordinates. -/
@[expose] def center (z : Coset m w) : ℚ := kleinCenter G (fun j => (z j).valMinAbs) i

/-- The preparation of the coordinate `i`. -/
@[expose] noncomputable def round : Apx (Coset m w) (Coset m w) (Dial (k + 5)) :=
  (Apx.ctl fun z : {z : Coset m w // z i = 0} => (Apx.exact (funMatrix (lift (depth n (sq / gsSq G i))
    (center G i z.1)))).mul (onLow (lineOp N k n (sq / gsSq G i) (-center G i z.1)))).conj (split i)

/-- For `i = n', …, 1`. -/
@[expose]
noncomputable def roundsOp (w : ℕ) : Apx (Coset m w) (Coset m w) (Dial (k + 5)) := .prod fun t => round N k n G sq t.rev

theorem mat_coordinate : (coordinate (w := w) N k n G sq i).mat =
    turnPhase N (k + 5) ^ depth n (sq / gsSq G i) • (round N k n G sq i).op := by
  have last (f : ZMod (2 ^ w) → ZMod (2 ^ w)) : funMatrix (fun y : ZMod (2 ^ w) × Dial (k + 5) => (f y.1, y.2)) =
      (Apx.exact (funMatrix f) : Apx _ _ (Dial (k + 5))).op := by
    ext
    simp [Apx.exact, funMatrix_apply, one_apply, Prod.ext_iff, ← ite_and, and_comm]
  rw [coordinate, mat_tidy]
  simp only [mat_through, mat_onSnd, mat_given, mat_seq, mat_writes, mat_lineCircuit, last, neg_neg,
    Ket.ctl_smul, submatrix_smul, Pi.smul_apply, Matrix.mul_smul]
  refine congrArg (_ • ·) ?_
  ext
  simp [round, Apx.conj, Apx.ctl, Ket.ctl, split, Subtype.ext_iff]
  rfl

variable {N k n G sq i}

omit [Turns] in
theorem center_congr {z z' : Coset m w} (h : ∀ j, j ≠ i → z j = z' j) : center G i z = center G i z' :=
  kleinCenter_congr G fun j hj => by rw [h j hj.ne']

theorem good_roundsOp (hl : ∀ i, depth n (sq / gsSq G i) ≤ w) :
    (roundsOp N k n G sq w).Good ((∑ i, depth n (sq / gsSq G i) : ℕ) * ((k + 5 : ℕ) * Turns.rotError N)) := by
  have each (i : Fin m) :
      (round (w := w) N k n G sq i).Good (depth n (sq / gsSq G i) * ((k + 5 : ℕ) * Turns.rotError N)) :=
    (Apx.Good.ctl (by positivity [Turns.rotError_nonneg N]) fun _ =>
      ((Apx.Good.exact (funMatrix_isometry (lift_injective (hl _)))).mul (good_onLow (hl _) good_lineOp)).mono
        (zero_add _).le).conj _
  refine (Apx.Good.prod_sum fun t : Fin m => each t.rev).mono (le_of_eq ?_)
  rw [Nat.cast_sum, Finset.sum_mul]
  exact Equiv.sum_comp Fin.revPerm fun i => depth n (sq / gsSq G i) * ((k + 5 : ℕ) * Turns.rotError N)

section
variable {K : ℕ} (hk : ∀ i, depth n (sq / gsSq G i) ≤ K) (hμ : ∀ j i, |gsMu G j i| ≤ 2 ^ K)
  (hw : (m + 1) * (K + 2) + 1 ≤ w)
include hk hμ hw

private theorem round_mulVec (i : Fin m) {ψ : Coset m w → ℂ}
    (hψ : ∀ z, ψ z ≠ 0 → z i = 0 ∧ ∀ j, i < j → factor (computed n k) n G sq (fun j => (z j).valMinAbs) j ≠ 0) :
    (round (w := w) N k n G sq i).ideal *ᵥ ψ =
      fun z => ψ (Function.update z i 0) * factor (computed n k) n G sq (fun j => (z j).valMinAbs) i := by
  have hl : depth n (sq / gsSq G i) ≤ w := (hk i).trans (by nlinarith)
  simp only [round, Apx.conj, Apx.ctl]
  refine (ctl_split_mulVec _ fun z hz => (hψ z hz).1).trans (funext fun z => ?_)
  by_cases h0 : ψ (Function.update z i 0) = 0
  · simp [h0]
  have same : center G i (Function.update z i 0) = center G i z := center_congr fun j hj => by simp [hj]
  obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.1 (lift_injective (c := center G i z) hl) (z i)
  have small (t) (h₁ : 0 ≤ t - start (depth n (sq / gsSq G i)) (center G i z))
      (h₂ : t - start (depth n (sq / gsSq G i)) (center G i z) < 2 ^ depth n (sq / gsSq G i)) : 2 * |t| < 2 ^ w :=
    (two_mul_abs_lt_of_later (e := 0) hμ (fun j hj => abs_add_le_of_factor_ne_zero (hk j) ((hψ _ h0).2 j hj))
      ((congrArg (|(t : ℚ) + ·|) same).trans_le (abs_add_le (hk i) h₁ h₂))).trans_le (pow_le_pow_right₀ one_le_two hw)
  have state := congrFun (ideal_lineOp (N := N) (k := k) (n := n) (q := sq / gsSq G i) (a := -center G i z))
    (.ofNat _ y.val)
  refine congrArg _ ?_
  change _ = ((line _ _ (center G i z) (z i).valMinAbs : ℝ) : ℂ)
  rw [← hy, line_lift hl _ y small]
  simp only [Apx.mul, Apx.exact, split, Equiv.coe_fn_mk, same]
  have column {f : ZMod (2 ^ w) → ZMod (2 ^ w)} (inj : f.Injective) (M : Matrix _ _ ℂ) :
      (funMatrix f * M) (f y) (0 : ZMod (2 ^ w)) = (M *ᵥ Pi.single 0 1) y := by
    rw [← funMatrix_mulVec_apply inj (M *ᵥ _), mulVec_mulVec, mulVec_single_one, col_apply]
  rw [column (lift_injective hl)]
  simp only [onLow, mulVec_single_one, col_apply, submatrix_apply, Ket.ctl, of_apply,
    ZMod.val_zero, Nat.zero_div, Nat.div_eq_zero_iff, (Nat.two_pow_pos _).ne', false_or]
  split_ifs with h
  · rw [Bits.val_ofNat, Nat.mod_eq_of_lt h, mulVec_single_one] at state
    exact .trans (congrArg _ (funext fun b => by simp [Bits.ofNat])) state
  · rfl

/-- The circuit with controlled rotations prepares `amp`. -/
theorem ideal_roundsOp :
    (roundsOp N k n G sq w).ideal *ᵥ ket 0 = fun z => (amp (computed n k) n G sq (fun j => (z j).valMinAbs) : ℂ) := by
  have := prodRev_mulVec_ket Fin.revPerm (fun z => z) (V := fun i => (round (w := w) N k n G sq i).ideal)
    (a := fun z i => factor (computed n k) n G sq (fun j => (z j).valMinAbs) i)
    (fun z i j hj => congrArg _ (factor_congr fun l hl => by
      rw [Function.update_of_ne ((Fin.rev_lt_rev.1 hj).trans_le hl).ne']))
    fun i ψ hψ => by
      simp only [funMatrix_id, one_mulVec]
      exact round_mulVec hk hμ hw i fun z hz => ⟨(hψ z hz).1, fun j hj =>
        Complex.ofReal_ne_zero.1 ((hψ z hz).2 j (Fin.rev_lt_rev.2 hj))⟩
  simp only [funMatrix_id, one_mulVec] at this
  simp only [amp, Complex.ofReal_prod]
  exact this

end

/-! ### The circuits are uniform -/

variable [Phase] [Extra] [Turns.Uniform] {Q : QCtx} (hQ : Q.Ok) {N k w m n d : Q.par.ι → ℕ} (hN : PolyU Q.par N)
  (hk : PolyU Q.par k) (hn : PolyU Q.par n) (hd : PolyU Q.par d)
include hQ

variable {l : Q.par.ι → ℕ} (hl : PolyU Q.par l)

include hl hd hN in
/-- The bits are prepared one after the other, each by a rotation whose angle `κ` depends on the lower bits. -/
private theorem stg_bits {κ : ∀ j, ℕ → ℕ → Bits (d (Q.π j))}
    (hκ : Poly (Q.lower l) fun x => κ x.1.1 x.1.2.1.n x.2.1) :
    QStg Q False ⊤ ⊤ fun j => rounds (l (Q.π j)) fun b => tidy <|
      through (fun x : Bits (l (Q.π j)) × Dial (d (Q.π j)) => (Function.update x.1 b 0, x.1 b, x.2)) <| onSnd fun x =>
        turnBy (N (Q.π j)) (κ j b (Bits.val x % 2 ^ b.1)) := by
  have dial := reg_dial hQ hd
  staged [stg_turnBy]

include hl hd in
/-- The circuit `E` acts on the lowest `l` bits of the register; then the residue modulo `2^l` is lifted to the integer
of the interval around `a`. -/
private theorem stg_register (hw : PolyU Q.par w) (le : ∀ i, l i ≤ w i) {a : Q.all.ι → ℚ} (ha : Poly Q.all a) {E}
    (line : QStg Q False ⊤ ⊤ E) : QStg Q False ⊤ ⊤ fun j =>
      through (fun y : ZMod (2 ^ w (Q.π j)) × Dial (d (Q.π j)) =>
        (y.1.val / 2 ^ l (Q.π j), Bits.ofNat (l (Q.π j)) y.1.val, y.2))
        (onSnd fun _ => E j) ⨾ writes (fun y => (lift (l (Q.π j)) (-a j) y.1, y.2)) Prod.fst := by
  have hl' : PolyU Q.all fun j => l (Q.π j) := hQ.poly hl
  have hW : Poly Q.all fun j => 2 ^ w (Q.π j) := (Poly.const 2).nat_pow (hQ.poly hw)
  have hL := (Poly.const 2).nat_pow hl'
  have reg := (QCtx.Reg.zmod hW).prod (reg_dial hQ hd)
  have high : Q.Occ (fun _ => ℕ) fun j h => h < 2 ^ (w (Q.π j) - l (Q.π j)) := .of_small (.of_le ((PBd.const 2).mul
    ((Poly.const 2).nat_pow ((hQ.poly hw).un_sub hl')).leafCount) fun _ _ h => leafCount_nat_mono h.le)
  have shift {P} : Poly (Q.all.ext (fun j => ZMod (2 ^ w (Q.π j)) × Dial (d (Q.π j))) P) fun p =>
      ((start (l (Q.π p.1)) (-a p.1) + (p.2.1.1.val % 2 ^ l (Q.π p.1) - start (l (Q.π p.1)) (-a p.1)) %
        2 ^ l (Q.π p.1) -
        p.2.1.1.val % 2 ^ l (Q.π p.1) : ℤ) : ZMod (2 ^ w (Q.π p.1))) := by
    poly [start]
  refine .seq (.through ?_ (line.second high)) (.writes ?_ [false] fun _ _ _ => rfl)
  · let join j (x : ℕ × Bits (l (Q.π j)) × Dial (d (Q.π j))) : ZMod (2 ^ w (Q.π j)) × Dial (d (Q.π j)) :=
      ((x.1 * 2 ^ l (Q.π j) + x.2.1.val : ℕ), x.2.2)
    refine .map hQ (.of_small reg) (high.prod line.src) join ?forward ?inverse (fun _ _ _ => Prod.ext (join_low _) rfl)
      (fun _ _ _ => ⟨div_lt (le _) _, trivial⟩) ?range
    case forward =>
      exact (Poly.var.fst.zmod_val.nat_div hL.weaken).mk
        ((Poly.bits_ofNat hl'.weaken Poly.var.fst.zmod_val).mk Poly.var.snd)
    case inverse =>
      exact (hW.weaken.zmod_natCast ((Poly.var.fst.nat_mul hL.weaken).nat_add Poly.var.snd.fst.bits_val)).mk
        Poly.var.snd.snd
    case range =>
      rintro - j x ⟨lt, -⟩
      refine ⟨join j x, trivial, fun y => ⟨?_, ?_⟩⟩
      · rintro rfl
        exact Prod.ext (join_low _).symm rfl
      · rintro rfl
        simp only [join, val_join (le _) lt, low_join]
  · have up {P} := (Poly.var.fst.zmod_add (shift (P := P))).mk Poly.var.snd
    have down {P} := (Poly.var.fst.zmod_sub (shift (P := P))).mk Poly.var.snd
    exact .bijection (fun j y => (unlift (l (Q.π j)) (-a j) y.1, y.2))
      (fun _ _ => Prod.ext (unlift_lift (le _) _) rfl) (fun _ _ => Prod.ext (lift_unlift (le _) _) rfl) up down

include hN hk hn in
/-- The circuit for one coordinate; `σᵢ²` and the coefficients of `aᵢ` are among its parameters. -/
theorem stg_coordinate (hw : PolyU Q.par w) (hm : PolyU Q.par m) {G : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ}
    {sq : Q.par.ι → ℚ} (fixed : Poly Q.par fun i => Klein.ortho (G i) (sq i)) {t : ∀ i, Fin (m i)}
    (ht : Poly Q.par t) (hl : ∀ i, depth (n i) (sq i / gsSq (G i) (t i)) ≤ w i) : QStg Q False ⊤ ⊤ fun j =>
      coordinate (w := w (Q.π j)) (N (Q.π j)) (k (Q.π j)) (n (Q.π j)) (G (Q.π j)) (sq (Q.π j)) (t (Q.π j)) := by
  have hW := (Poly.const 2).nat_pow (hQ.poly hw)
  have rest : Q.Occ (fun j => Coset (m (Q.π j)) (w (Q.π j))) fun j z => z (t (Q.π j)) = 0 := by staged
  let R := Q.ext _ fun j (z : Coset (m (Q.π j)) (w (Q.π j))) => z (t (Q.π j)) = 0
  let a (p : R.all.ι) := -kleinCenter (G (Q.π p.1)) (fun j => (p.2.1 j).valMinAbs) (t (Q.π p.1))
  have column : Poly Q.par fun i j => gsMu (G i) j (t i) :=
    .lam (.fin hm) ((fixed.snd.rows.weaken.app .var).app ht.weaken)
  have center : Poly R.all a := (Poly.shift (hQ.poly column).weaken .var).rat_neg
  have ok : R.Ok := hQ.ext rest.small
  let q i := sq i / gsSq (G i) (t i)
  have hq : Poly Q.par q := fixed.fst.app ht
  have bits := polyU_depth hq hn
  have dial := hk.un_add (.const (UnaryNumber.mk 5))
  unfold coordinate lineCircuit
  refine .tidy <| .through (.entry hQ (by staged) (by staged) (reg_dial hQ dial) (hQ.poly ht) hW.zmod_zero)
    (.onSnd (P := ⊤) (P' := ⊤) hQ rest (.given_share ok center fun held => ?_))
  let R' := R.ext _ fun p c => c = a p
  replace ok : R'.Ok := ok.ext center.small
  let angle (p : R'.all.ι) := angleBits (n (Q.π p.1.1)) (k (Q.π p.1.1)) (q (Q.π p.1.1)) (a p.1)
  have angles : Poly (R'.lower fun i => depth (n i) (q i)) fun x => angle x.1.1 x.1.2.1.n x.2.1 :=
    poly_angleBits (ok.poly hq).weaken⁺ held.weaken⁺ (ok.poly hn).weaken⁺ (ok.poly hk).weaken⁺ (Poly.weaken .var) .var
  have line := stg_bits (κ := angle) ok hN dial bits angles
  exact stg_register ok dial bits hw hl held line

end QL.P02.Prep

/-! ## Paper 2, Lemma B.1: Gaussian states -/

namespace QL.P02

open Euclid Real Matrix Ket Prep

private theorem centered_eq {w : ℕ} (c : ZMod (2 ^ w)) : centered c = c.valMinAbs ∨
    2 ^ w ≤ 2 * |centered c| ∧ 2 ^ w ≤ 2 * |c.valMinAbs| := by
  rw [centered, ZMod.valMinAbs_def_pos]
  have := c.val_lt
  zify at this
  split_ifs with h₁ h₂ h₂
  · exact .inl rfl
  · omega
  · have : 2 * c.val = 2 ^ w := by omega
    zify at this
    exact .inr ⟨by rw [abs_of_nonpos (by omega)]; omega, by rw [Nat.abs_cast]; omega⟩
  · exact .inl (by simp)

variable {Γ : Ctx} {d n l p : Γ.ι → ℕ} {B : ∀ i, List (QVec (d i))}

/-- The operators of the circuit of Lemma B.1. -/
@[expose] noncomputable def prepOp [Turns] {d : ℕ} (B : List (QVec d)) (n l : ℕ) (sq : ℚ) (w p e : ℕ) :
    Apx (Coset B.length w) (Coset B.length w) (Dial (prepDigits B n l sq p + 5)) :=
  roundsOp e (prepDigits B n l sq p) n (fineGram B l) sq w

theorem mat_gaussianState [Turns] {d : ℕ} (B : List (QVec d)) (n l : ℕ) (sq : ℚ) (w p e : ℕ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ (Turns.Exact → z = 1) ∧
      (gaussianState B n l sq w p e).mat = z • (prepOp B n l sq w p e).op := by
  simp only [gaussianState, Staged.mat_rounds, mat_coordinate, prodRev_smul]
  exact ⟨_, by simp [norm_turnPhase], fun exact => by simp [turnPhase, exact.rotPhase_eq], rfl⟩

/-- The errors of the rotations and of the phase shifts add up to at most `2^(-p)`. -/
theorem errors_le {d : ℕ} (B : List (QVec d)) (n l : ℕ) (sq : ℚ) (p : ℕ) :
    let ε : ℝ := 2⁻¹ ^ (p + Nat.clog 2 (turnCount B n l sq p))
    (∑ c, depth n (sq / gsSq (fineGram B l) c) : ℕ) * ((prepDigits B n l sq p + 5 : ℕ) * ε) +
      B.length * l.choose 2 * ε ≤ 2⁻¹ ^ p := by
  intro ε
  calc _ = turnCount B n l sq p * ε := by
        rw [turnCount]
        push_cast
        ring
    _ ≤ 2⁻¹ ^ p := by logs [ε]

/-- The vector that the circuit with controlled rotations prepares. -/
@[expose] noncomputable def prepAmp {d : ℕ} (B : List (QVec d)) (n l : ℕ) (sq : ℚ) (p : ℕ) (e : Coefficients B.length) :
    ℂ :=
  amp (computed n (prepDigits B n l sq p)) n (fineGram B l) sq e

/-- The prepared vector is a unit vector within `e^(-n) + 2^(-p)` of the Gaussian state. -/
private theorem prepAmp_close {d n l p : ℕ} {B : List (QVec d)} {sq : ℚ} (h : Indep B) (rank : B.length ≤ n)
    (n8 : 8 ≤ n) (pos : 0 < sq) (fine : ∀ c, √n * ‖dualFamily (fam B) c‖ ≤ √sq * 2 ^ l) :
    HasSum (fun e => ‖prepAmp B n l sq p e‖ ^ 2) 1 ∧
      √(∑' e, ‖prepAmp B n l sq p e - squareRootState (gridGaussian (fam B) l √sq) e‖ ^ 2) ≤ exp (-n) + 2⁻¹ ^ p := by
  have posDef := h.posDef_fineGram l
  have wide (c) : n * gsSq (fineGram B l) c ≤ sq := mod_cast h.mul_gsSq_fineGram_le pos n.cast_nonneg (fine c)
  obtain ⟨unit, close⟩ := amp_close (Θ := computed n (prepDigits B n l sq p)) posDef n8 rank wide pos
    (ε₁ := 2⁻¹ ^ prepDigits B n l sq p) (by positivity)
    (fun c => Finset.single_le_sum (f := fun c => depth n (sq / gsSq (fineGram B l) c)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ c))
    fun c a b hb r _ => abs_computed_sub_le (by omega) ((le_div_iff₀ (gsSq_pos posDef c)).2 (wide c)) hb a r
  unfold prepAmp
  refine ⟨by simpa using unit, ?_⟩
  have law : gridGaussian (fam B) l √sq = formLaw ((sq : ℝ)⁻¹ • (fineGram B l).map (Rat.cast : ℚ → ℝ)) 0 := by
    rw [← xLaw_grid, xLaw_eq, h.map_fineGram, sq_sqrt (by positivity)]
  simp only [law, squareRootState, ← Complex.ofReal_sub, Complex.norm_real, norm_eq_abs, sq_abs]
  refine close.trans (add_le_add_right ?_ _)
  rw [prepDigits, pow_add, ← Nat.cast_mul, mul_left_comm, inv_pow 2 (Nat.clog ..), ← div_eq_mul_inv]
  exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (mod_cast Nat.le_pow_clog one_lt_two _)
    (by positivity))

/-- What the proof of Lemma B.1 fixes before the circuit: the numbers `σᵢ²` and the coefficients of the linear functions
`aᵢ`; the number of rotated qubits; the number of digits of the angles. -/
@[expose] noncomputable def prepData {d : ℕ} (B : List (QVec d)) (n l : ℕ) (sq : ℚ) (p : ℕ) :
    Klein.Ortho B.length × ℕ × UnaryNumber :=
  (Klein.ortho (fineGram B l) sq, ∑ c, depth n (sq / gsSq (fineGram B l) c), ⟨prepDigits B n l sq p⟩)

variable {sq : Γ.ι → ℚ}

theorem poly_prepData (hB : Poly Γ B) (fixed : Poly Γ fun i => Klein.ortho (fineGram (B i) (l i)) (sq i))
    (hn : PolyU Γ n) (hp : PolyU Γ p) : Poly Γ fun i => prepData (B i) (n i) (l i) (sq i) (p i) := by
  refine fixed.share ?_
  keep fixed
  have qubits : Poly Γ fun i => ∑ c, depth (n i) (sq i / gsSq (fineGram (B i) (l i)) c) :=
    .finset_sum_nat (by poly) (polyU_depth (fixed.fst.weaken.app .var) hn.weaken).toPoly
  refine qubits.share ?_
  keep qubits
  exact fixed.mk (qubits.mk (hp.un_add ((Poly.const 2).un_clog (hB.un_length.toPoly.nat_mul qubits))))

theorem poly_turnCount (hB : Poly Γ B) (hl : PolyU Γ l)
    (fixed : Poly Γ fun i => prepData (B i) (n i) (l i) (sq i) (p i)) :
    Poly Γ fun i => turnCount (B i) (n i) (l i) (sq i) (p i) := by
  have qubits : Poly Γ fun i => ∑ c, depth (n i) (sq i / gsSq (fineGram (B i) (l i)) c) := fixed.snd.fst
  have digits : Poly Γ fun i => prepDigits (B i) (n i) (l i) (sq i) (p i) := PolyU.toPoly fixed.snd.snd
  have rank := hB.un_length.toPoly
  have bits := hl.toPoly
  simp only [turnCount, Nat.choose_two_right]
  poly

variable (Γ B n l sq p) in
/-- These numbers are written next to the input. -/
abbrev prepCtx : Ctx := Γ.ext _ fun i x => x = prepData (B i) (n i) (l i) (sq i) (p i)

theorem le_prepCtx {Δ : Ctx} {φ : Δ.ι → Γ.ι} (le : Δ.Le Γ φ)
    (fixed : Poly Δ fun j => prepData (B (φ j)) (n (φ j)) (l (φ j)) (sq (φ j)) (p (φ j))) :
    Δ.Le (prepCtx Γ n l p B sq) fun j => ⟨φ j, _, rfl⟩ := by poly

theorem poly_prepData_var : Poly (prepCtx Γ n l p B sq) fun x => prepData (B x.1) (n x.1) (l x.1) (sq x.1) (p x.1) :=
  Poly.var.congr fun x => x.2.2

/-- P02 Lemma B.1. The circuit with controlled rotations is `(prepOp ..).ideal`; `gaussianState`, whose operator is
`(prepOp ..).op` up to a phase, approximates each of them within `rotError e ≤ 2^(-e)`. The register holds the
coefficients modulo `2^w`, for any `w ≥ w₀`. The gates read `prepData`, which `poly_fineOrtho` and `poly_prepData`
compute from `(B, τ²)`. -/
theorem exists_prep [Turns] [Phase] [Extra] [Turns.Uniform] {e : Γ.ι → ℕ} (hΓ : (QCtx.of Γ).Ok) (hB : Poly Γ B)
    (hn : PolyU Γ n) (he : PolyU Γ e) (fixed : Poly Γ fun i => prepData (B i) (n i) (l i) (sq i) (p i))
    (indep : ∀ i, Indep (B i)) (rank : ∀ i, (B i).length ≤ n i) (n8 : ∀ i, 8 ≤ n i) (pos : ∀ i, 0 < sq i) :
    ∃ w₀, PolyU Γ w₀ ∧ ∀ w, PolyU Γ w → (∀ i, w₀ i ≤ w i) →
    QStg (.of Γ) False ⊤ ⊤ (fun i => gaussianState (B i) (n i) (l i) (sq i) (w i) (p i) (e i)) ∧ ∀ i,
      Roomy (B i) (n i) (l i) (sq i) (w i) ∧ (prepOp (B i) (n i) (l i) (sq i) (w i) (p i) (e i)).Good
        ((∑ c, depth (n i) (sq i / gsSq (fineGram (B i) (l i)) c) : ℕ) *
          ((prepDigits (B i) (n i) (l i) (sq i) (p i) + 5 : ℕ) * Turns.rotError (e i))) ∧
      (∀ e, prepAmp (B i) (n i) (l i) (sq i) (p i) e ≠ 0 → ∀ c, 2 * |e c| < 2 ^ w₀ i) ∧
      (∀ c, ((prepOp (B i) (n i) (l i) (sq i) (w i) (p i) (e i)).ideal *ᵥ ket 0) c =
        prepAmp (B i) (n i) (l i) (sq i) (p i) fun t => centered (c t)) ∧
      ((∀ c, √(n i) * ‖dualFamily (fam (B i)) c‖ ≤ √(sq i) * 2 ^ l i) →
        HasSum (fun e => ‖prepAmp (B i) (n i) (l i) (sq i) (p i) e‖ ^ 2) 1 ∧
        √(∑' e, ‖prepAmp (B i) (n i) (l i) (sq i) (p i) e - squareRootState (gridGaussian (fam (B i)) (l i) √(sq i))
          e‖ ^ 2) ≤
          exp (-n i) + 2⁻¹ ^ p i) := by
  have hm := hB.un_length
  have hl : PolyU (Γ.all fun i => Fin (B i).length) fun x =>
      depth (n x.1) (sq x.1 / gsSq (fineGram (B x.1) (l x.1)) x.2.1) :=
    polyU_depth (fixed.fst.fst.weaken.app .var) hn.weaken
  obtain ⟨K₁, hK₁, le₁⟩ := hl.bd.of_ext (PolyEnum.fin hm).small
  obtain ⟨K, hK, le⟩ := hΓ.unary _ (hK₁.add fixed.fst.snd.leafCount)
  have hk i c : depth (n i) (sq i / gsSq (fineGram (B i) (l i)) c) ≤ K i :=
    (le₁ i c trivial).trans (le_self_add.trans (le i))
  have hμ i j c : |gsMu (fineGram (B i) (l i)) j c| ≤ 2 ^ K i :=
    rat_abs_le_of_leafCount ((leafCount_entry_le (of (gsMu _)) j c).trans (le_add_self.trans (le i)))
  refine ⟨fun i => ((B i).length + 1) * (K i + 2) + 1,
    (hm.un_succ.un_mul (hK.un_add (.const (UnaryNumber.mk 2)))).un_succ,
    fun w hw ge => ?_⟩
  have fits i c : depth (n i) (sq i / gsSq (fineGram (B i) (l i)) c) ≤ w i := (hk i c).trans (by nlinarith [ge i])
  refine ⟨?_, fun i => ?_⟩
  · have angleDigits : PolyU Γ fun i => prepDigits (B i) (n i) (l i) (sq i) (p i) := fixed.snd.snd
    have register : (QCtx.of Γ).Reg fun i => Coset (B i).length (w i) :=
      .pi (.fin hm) (.zmod ((Poly.const 2).nat_pow hw))
    have each := stg_coordinate (t := fun p => Fin.rev ⟨p.2.1.n, p.2.2⟩)
      (hQ := hΓ.round fun i => (B i).length) (hN := he.weaken) (hk := angleDigits.weaken) (hn := hn.weaken)
      (hw := hw.weaken) (hm := hm.weaken) (fixed := fixed.fst.weaken)
      (ht := hm.toPoly.weaken.fin_rev (PolyU.toPoly .var).fin_mk) (hl := fun p => fits p.1 _)
    unfold gaussianState
    exact .rounds hΓ hm (.of_small (register.prod (reg_dial hΓ (angleDigits.un_add (.const (UnaryNumber.mk 5)))))) each
  set k := prepDigits (B i) (n i) (l i) (sq i) (p i)
  have supp (e) (he : amp (computed (n i) k) (n i) (fineGram (B i) (l i)) (sq i) e ≠ 0) (c) :
      2 * |e c| < 2 ^ (((B i).length + 1) * (K i + 2) + 1) :=
    two_mul_abs_lt_of_abs_add_le (e := 0) (hμ i) fun j _ =>
      abs_add_le_of_factor_ne_zero (hk i j) (Finset.prod_ne_zero_iff.1 he j (Finset.mem_univ _))
  refine ⟨fun _ _ near => (two_mul_abs_lt_of_abs_add_le (e := 0) (hμ i) fun j hj => (near j hj).trans
      (pow_le_pow_right₀ one_le_two (Nat.succ_le_succ (hk i j)))).trans_le (pow_le_pow_right₀ one_le_two (ge i)),
    good_roundsOp (fits i), fun e he => supp e (Complex.ofReal_ne_zero.1 he), fun c => ?_,
    prepAmp_close (indep i) (rank i) (n8 i) (pos i)⟩
  unfold prepAmp prepOp
  rw [ideal_roundsOp (hk i) (hμ i) (ge i)]
  by_cases e : ∀ t, centered (c t) = (c t).valMinAbs
  · simp only [e]
  obtain ⟨t, ht⟩ := not_forall.1 e
  obtain ⟨a, b⟩ := (centered_eq (c t)).resolve_left ht
  have le : (2 : ℤ) ^ (((B i).length + 1) * (K i + 2) + 1) ≤ 2 ^ w i := pow_le_pow_right₀ one_le_two (ge i)
  have outside (e : Fin (B i).length → ℤ) (h : 2 ^ w i ≤ 2 * |e t|) :
      amp (computed (n i) k) (n i) (fineGram (B i) (l i)) (sq i) e = 0 :=
    by_contra fun h' => (supp _ h' t).not_ge (le.trans h)
  exact congrArg Complex.ofReal
    ((outside (fun t => (c t).valMinAbs) b).trans (outside (fun t => centered (c t)) a).symm)

end QL.P02
