/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.GateSets.Further
import QL.P01.Four.Stage.PolyStage
import QL.Quantum.Stages.Count
import QL.Quantum.Stages.Rules.Forms
public import QL.P01.Stab.Conversion.Staged
public import QL.P01.Four.Stage
import QL.Num.ZMod.Basic
public import PaperDetails.Common.Fourier

/-! # The circuits of Construction 37.11 as uniform circuits

The gate `diag(1, 1, 1, exp(2πi/16))` is a parameter `G`: the gate itself in the circuits of the paper, its compilation
by Fact A.10 (b) in the circuits of the machine (paragraph after the proof of Theorem 37.13). -/

public section

namespace QL

open Crypto Matrix Ket Sieve F2 Stab Four
open scoped Kronecker

namespace Four

section
variable {Γ J J' Y N : Type} [Group Γ] [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] [Fintype Y]
  [DecidableEq Y] [Fintype N] [DecidableEq N] {c b d : ℕ} {ε : ℝ}

/-! ## The gate of order `16` and the Fourier transform -/

section
open Real Complex
variable {A : Type} [DecidableEq A] {l : ℕ} (G : ZMod 2 → Staged N N)

/-- The gate on two qubits of the register, whose contents have the product `c x`. -/
@[expose] noncomputable def gateApx (c : A → ZMod 2) : Apx A A N :=
  ⟨ctl fun x => (G (c x)).mat, diagonal fun x => cexp (2 * π * I * ((c x).val / 16))⟩

/-- `G` carries the gate out within `ε`, and contains no copy of a named circuit. -/
structure IsGate [Zero N] (ε : ℝ) : Prop where
  good : ∀ {A : Type} [Fintype A] [DecidableEq A] (c : A → ZMod 2), (gateApx G c).Good ε
  plain : ∀ c a, (G c).count a = 0

theorem isGate_phaseGate [Zero N] : IsGate (phaseGate N) 0 := by
  refine ⟨fun c => ?_, fun _ _ => rfl⟩
  have exact : gateApx (phaseGate N) c = .exact (gateApx (phaseGate N) c).ideal := by
    refine congrArg (Apx.mk · _) ?_
    ext ⟨x, s⟩ ⟨y, t⟩
    simp only [gateApx, phaseGate, Staged.mat_step, Ket.ctl, of_apply, Matrix.smul_apply, one_apply,
      kroneckerMap_apply, diagonal_apply]
    split_ifs <;> simp [*]
  exact exact ▸ .exact (isUnitary_diagonal fun _ => by simp [Complex.norm_exp, -ZMod.natCast_val])

theorem isGate_compiledGate (e : ℕ) : IsGate (compiledGate e) (2⁻¹ ^ e) := by
  refine ⟨fun c => ?_, fun _ _ => ?_⟩
  · have shift : gateApx (compiledGate e) c = ByBits.shiftReg e 4 (fun _ => .ofNat 4 1) (c · = 1) := by
      refine congrArg₂ Apx.mk (ByBits.mat_shiftBy ..) (.trans (congrArg _ (funext fun x => ?_))
        (ByBits.ideal_shiftReg e 4 (fun _ => .ofNat 4 1) (c · = 1)).symm)
      obtain zero | one := ZMod.two_cases (c x)
      · simp [zero]
      · simp [one, Bits.val_ofNat, ZMod.val_one, mul_right_comm]
        norm_num
    exact shift ▸ ByBits.good_shiftReg ..
  · simpa [compiledGate, ByBits.shiftBy] using Staged.count_rounds_eq_zero fun _ => rfl

/-- The phase shifts after the Hadamard gate on the digit `a` of the coordinate `i`. -/
@[expose] noncomputable def powersApx (a : Fin l) (i : J) : Apx (Fin l → J → ZMod 2) (Fin l → J → ZMod 2) N :=
  .prod fun b : Fin a => .prod fun _ : Fin (2 ^ (3 + b - a : ℕ)) =>
    (gateApx G fun x => x a i * x (b.castLE a.2.le) i).adj

private theorem mat_gatePowers (a : Fin l) (i : J) : (gatePowers G a i).mat = (powersApx G a i).op := by
  simp only [gatePowers, Staged.mat_rounds, Staged.mat_onSnd, Staged.mat_adj, ← ctl_conjTranspose]
  rfl

theorem twiddles_powersApx (hl : l ≤ 4) : ByBits.Twiddles (l := l) (J := J) (powersApx G) := fun a i => by
  have angle : ∀ y : Fin l → ZMod 2, 16 * ((y a).val * (Bits.val y % 2 ^ (a : ℕ))) =
      2 ^ (a + 1 : ℕ) * ∑ b : Fin a, 2 ^ (3 + b - a : ℕ) * (y a * y (b.castLE a.2.le)).val := by
    interval_cases l <;> revert a <;> decide +kernel
  simp only [powersApx, Apx.prod, Apx.adj, gateApx, diagonal_conjTranspose, prodRev_diagonal]
  refine congrArg diagonal (funext fun x => ?_)
  have := congrArg (Nat.cast (R := ℂ)) (angle fun b => x b i)
  simp only [Pi.star_apply, star_def, ← exp_conj, ← Complex.exp_sum, Finset.sum_const, map_mul, map_div₀, conj_ofReal,
    conj_I, map_ofNat, map_natCast, Finset.card_fin, nsmul_eq_mul, ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  push_cast at this ⊢
  simp only [mul_left_comm _ (2 * π * -I), ← Finset.mul_sum]
  field_simp
  linear_combination this

variable {G}

private theorem good_powersApx [Zero N] (hG : IsGate G ε) (hl : l ≤ 4) (a : Fin l) (i : J) :
    (powersApx G a i).Good (12 * ε) := by
  have h0 := (hG.good (A := Unit) 0).nonneg
  have power (b : Fin a) : (Apx.prod fun _ : Fin (2 ^ (3 + b - a : ℕ)) =>
      (gateApx G fun x : Fin l → J → ZMod 2 => x a i * x (b.castLE a.2.le) i).adj).Good (4 * ε) := by
    refine (Apx.Good.prod fun _ => (hG.good _).adj).mono (mul_le_mul_of_nonneg_right ?_ h0)
    exact_mod_cast Nat.pow_le_pow_right two_pos (by omega : (3 + b - a : ℕ) ≤ 2)
  have lower : (a : ℝ) ≤ 3 := mod_cast (by omega : (a : ℕ) ≤ 3)
  exact (Apx.Good.prod power).mono (by nlinarith)

end

private theorem good_of_eq {A : Type} [Fintype A] [DecidableEq A] [Zero N] {X : Apx A A N} {U U₀} (h : X.Good ε)
    (op : U = X.op) (ideal : U₀ = X.ideal) : (Apx.mk U U₀).Good ε := op ▸ ideal ▸ h

/-- An operator that is carried out without error. -/
theorem _root_.QL.Ket.Near.eq {A : Type} [Fintype A] [Zero N] {U : Matrix (A × N) (A × N) ℂ} {U₀ : Matrix A A ℂ}
    (h : Ket.Near U U₀ 0) (ψ : A → ℂ) : U *ᵥ tensorOfTwo ψ (ket 0) = tensorOfTwo (U₀ *ᵥ ψ) (ket 0) := by
  rw [← sub_eq_zero, ← nsq_eq_zero_iff, Quantum.nsq_eq_sq_knorm,
    ((h ψ).trans_eq (zero_mul _)).antisymm (Quantum.knorm_nonneg _), zero_pow two_ne_zero]

/-- The Fourier transform of `S`, with `G` for the gate. -/
theorem good_fourierS [Zero N] [Enumeration J] [Enumeration J'] {G : ZMod 2 → Staged N N} (hG : IsGate G ε) :
    (Apx.mk (fourierS G J J').mat (dftS J J')).Good (48 * (Enumeration.card J + Enumeration.card J') * ε) := by
  have four := ByBits.good_fourierOf (J := J) (good_powersApx hG le_rfl)
  have two := ByBits.good_fourierOf (J := J') (good_powersApx hG (by omega : 2 ≤ 4))
  refine (good_of_eq ((Apx.Good.ctl (C := J → ZMod 16) two.nonneg fun _ => two).mul
    ((Apx.Good.ctl (C := J' → ZMod 4) four.nonneg fun _ => four).conj (Equiv.prodComm ..))) ?_ (.symm ?_)).mono ?_
  · simp only [fourierS, Staged.mat_seq, Staged.mat_through, Staged.mat_onSnd, ByBits.mat_fourierBy (mat_gatePowers G)]
    rfl
  · simp only [Apx.mul, Apx.ctl, Apx.conj, ByBits.ideal_fourierOf (twiddles_powersApx G le_rfl),
      ByBits.ideal_fourierOf (twiddles_powersApx G (by omega : 2 ≤ 4))]
    refine (congrArg₂ (· * ·) (ctl_const _) (ctl_const_swap _)).trans ?_
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, dftS_eq]; rfl
  · have := two.nonneg
    simp only [Fin.sum_const, nsmul_eq_mul] at this ⊢
    push_cast at this ⊢
    linarith

private theorem good_around [Zero N] {O : Type} [Fintype O] [DecidableEq O] {P : Apx (J × Y) (J × Y) N} (hP : P.Good ε)
    {U : J → Matrix O O ℂ} (hU : ∀ η, IsUnitary (U η)) : (((Apx.ctl fun _ : O => P.adj).mul
      (.exact ((ctl fun x : J × Y => U x.1).submatrix Prod.swap Prod.swap))).mul (Apx.ctl fun _ => P)).Good (2 * ε) :=
  (((Apx.Good.ctl hP.nonneg fun _ => hP.adj).mul (.exact ((isUnitary_ctl fun x : J × Y => hU x.1).submatrix
    (Equiv.prodComm ..)))).mul (.ctl hP.nonneg fun _ => hP)).mono (le_of_eq (by ring))

/-! ## The operators of the circuits -/

open Staged

variable {n : ℕ} {R : Type} [Fintype R] [DecidableEq R] {e : Γ ≃ V n} {T : Action (V (n + n)) R}
  {Δ : Representation (Γ × Γ) R}

omit [Group Γ] in
theorem fstOf_pairCode (g : Γ × Γ) : fstOf (pairCode e e g) = e g.1 := funext fun _ => Fin.append_left ..

omit [Group Γ] in
theorem sndOf_pairCode (g : Γ × Γ) : sndOf (pairCode e e g) = e g.2 := funext fun _ => Fin.append_right ..

theorem square_of : square (.of e) = .of (pairCode e e) := rfl

theorem _root_.QL.Stab.Action.Is.onBoth {T : Action (V n) R} {Δ : Representation Γ R} (h : T.Is e Δ) :
    (onBoth T).Is (pairCode e e) (Δ.prod Δ) := fun g => by
  rw [Four.onBoth, mat_tensor, mat_given, mat_given, fstOf_pairCode, sndOf_pairCode, h, h]
  rfl

theorem _root_.QL.Stab.Action.Is.onDiagonal (h : T.Is (pairCode e e) Δ) : (onDiagonal T).Is e (Δ.comp (diag Γ)) :=
  fun g => (mat_given ..).trans (h (g, g))

variable {T : Regs c b d → Action (V (n + n)) R} {Δ : Regs c b d → Representation (Γ × Γ) R}
  (h : ∀ p, (T p).Is (pairCode e e) (Δ p))
include h

private theorem mat_onAll (g : Regs c b d × ZMod 2 → Γ) :
    (onAll T fun x => e (g x)).mat = (Representation.pi Δ).act (pairUp Γ _ g) := by
  rw [onAll, mat_eachOf]
  exact congrArg piKron (funext fun p => (mat_given ..).trans (h p (g (p, 0), g (p, 1))))

theorem _root_.QL.Stab.Action.Is.stageAction :
    (stageAction (e 1) T).Is (pairCode e e) (stageRep (Representation.pi Δ)) := fun g => by
  simp only [Four.stageAction, mat_seq, mat_onFst_const, mat_clean, one_kronecker_one, Matrix.mul_one, Matrix.one_mul,
    mat_onSnd, fstOf_pairCode, sndOf_pairCode, ← apply_ite e, mat_onAll h]
  rfl

variable [Zero N] {F : Staged (Fam c b d × N) (Fam c b d × N)} (hF : (Apx.mk F.mat (dftS _ _)).Good ε)
  (φ : Sg (Fin c) (Fin b) → Γ)
include hF

/-- Phase estimation with `F` for the Fourier transform. -/
private theorem good_estimateAll : (Apx.mk (estimateAll F (fun u => e (φ u)) T).mat
    (phaseOp ((Representation.pi Δ).comp (pairUp Γ _)) (allFactors φ))).Good ε := by
  refine (good_of_eq (hF.left.mul (.exact ((isUnitary_ctl fun u => ((Representation.pi Δ).comp (pairUp Γ _)).unitary
    (allFactors φ u)).mul (isUnitary_hadS.kronecker .one)))) ?_ (congrArg (· * _) (Apx.ideal_left _).symm)).mono
      (add_zero ε).le
  simp only [estimateAll, mat_seq, mat_through, mat_onFst_const, mat_andThen, mat_step, mat_onAll h]
  refine congrArg₂ (· * ·) ?_ rfl
  ext
  simp [Apx.left, Apx.conj, Apx.ctl, Ket.ctl, one_apply]

/-- The circuit `W_i` applies the Fourier transform twice. -/
theorem _root_.QL.Stab.Action.Is.good_stage :
    (Apx.mk (stageCircuit F (fun u => e (φ u)) T).mat (stageOp d φ (Representation.pi Δ))).Good (2 * ε) := by
  refine good_of_eq (good_around (good_estimateAll h hF φ) Fam.isUnitary_select) ?_ <| by
    simp only [Apx.mul, Apx.ctl, Apx.adj, Apx.exact, ctl_const]; rfl
  let order : StageReg c b d (Regs c b d → R) × N ≃ Raw c b d × (Fam c b d × (Regs c b d → R)) × N :=
    (Equiv.prodAssoc ..).trans (arrangement.prodCongr (.refl _))
  have outer (P : Matrix ((Fam c b d × (Regs c b d → R)) × N) _ ℂ) : ((1 : Matrix (Raw c b d) _ ℂ) ⊗ₖ P).submatrix
      order order = (Ket.ctl fun _ => P).submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..) := by
    ext
    simp [order, Ket.ctl, one_apply]
  rw [stageCircuit, mat_through, mat_seq, mat_seq, mat_onSnd_const, mat_onSnd_const, mat_seq, mat_seq,
    mat_onFst_const, mat_onFst_const, mat_clean, one_kronecker_one, one_kronecker_one, Matrix.mul_one, Matrix.one_mul,
    mat_adj]
  refine (submatrix_mul_equiv _ _ order order order).symm.trans (congrArg₂ (· * ·)
    ((submatrix_mul_equiv _ _ order order order).symm.trans (congrArg₂ (· * ·) (outer _) ?_)) (outer _))
  ext ⟨⟨s, η, y⟩, z⟩ ⟨⟨s', η', y'⟩, z'⟩
  have arranged (x) : arrangement (c := c) (b := b) (d := d) x = arrange x := rfl
  simp only [order, mat_onFst, Apx.exact, Ket.ctl, one_apply, ← Fam.mat_selection, submatrix_apply, of_apply,
    kroneckerMap_apply, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Prod.map, arranged, Prod.swap,
    Equiv.coe_refl, id, Prod.mk.injEq]
  grind

end

variable [Extra]

/-- What the proofs need of the circuit that stands for the gate: it carries the gate out within the precision asked
for, and its inverse on two digits of one coordinate is a uniform circuit. -/
class Sixteenth.Ok [Sixteenth] : Prop where
  isGate (e : ℕ) : IsGate (Sixteenth.gate e) (2⁻¹ ^ e)
  inverse {Q : QCtx} {J : Q.par.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, Enc.Injective (J i)]
    (hQ : Q.Ok)
    (hJ : PolyEnum Q.par J) {e : Q.par.ι → ℕ} (he : PolyU Q.par e) {l : ℕ} {a b : Q.par.ι → Fin l}
    (ha : Poly Q.par a) (hb : Poly Q.par b) (apart : ∀ i, a i ≠ b i) {k : ∀ i, J i} (hk : Poly Q.par k) :
    QStg Q True ⊤ ⊤ fun j => .onSnd fun x : Fin l → J (Q.π j) → ZMod 2 =>
      (Sixteenth.gate (e (Q.π j)) (x (a (Q.π j)) (k (Q.π j)) * x (b (Q.π j)) (k (Q.π j)))).adj

attribute [instance low] Sixteenth.compiled

instance : Sixteenth.Ok where
  isGate := isGate_compiledGate
  inverse {Q J} _ _ _ hQ hJ _ he l _ _ ha hb _ _ hk := by
    have both := (ByBits.poly_digit hQ hJ (l := fun _ => l) ha hk).zmod_mul
      (ByBits.poly_digit hQ hJ (l := fun _ => l) hb hk)
    staged [Sixteenth.gate, Sixteenth.compiled, compiledGate, ByBits.stg_shiftBy]

/-- The gate is applied as it is, if it is among the further gates. -/
theorem Sixteenth.ok_printed {g : BinaryTree} (h : Extra.Names g GateSet.phase16) : @Sixteenth.Ok _ .printed :=
  @Sixteenth.Ok.mk _ .printed
    (fun _ => ⟨fun c => (isGate_phaseGate.good c).mono (by positivity), isGate_phaseGate.plain⟩)
    fun {Q J} _ _ _ hQ hJ _ _ l a b ha hb _ k hk => by
    have reg : Q.Reg fun j => Fin l → J (Q.π j) → ZMod 2 := by staged
    have gate := QOp.phase16 h (Q := Q.reg _) (hQ.ext reg) (ByBits.reg_anc _)
      (u := fun j _ => (finTwoEquiv : ZMod 2 ≃ Bool) (j.2.1 (a (Q.π j.1)) (k (Q.π j.1))))
      (v := fun j _ => (finTwoEquiv : ZMod 2 ≃ Bool) (j.2.1 (b (Q.π j.1)) (k (Q.π j.1))))
      (ByBits.poly_digit hQ hJ (l := fun _ => l) ha hk).bitEquiv.weaken
      (ByBits.poly_digit hQ hJ (l := fun _ => l) hb hk).bitEquiv.weaken
    have phase (x y : ZMod 2) : (diagonal fun _ : Spare =>
      if (finTwoEquiv : ZMod 2 ≃ Bool) x && (finTwoEquiv : ZMod 2 ≃ Bool) y then
        Complex.exp (2 * Real.pi * Complex.I / 16) else 1) =
        Complex.exp (2 * Real.pi * Complex.I * ((x * y).val / 16)) • 1 := by
      obtain rfl | rfl := x.two_cases <;> obtain rfl | rfl := y.two_cases <;>
        simp [finTwoEquiv, smul_one_eq_diagonal, ZMod.val_one, div_eq_mul_inv]
    have step := QStg.unitary (rev := True) (gate.congr fun _ => phase ..) fun _ => by
      simp [smul_smul, ← Complex.exp_conj, ← Complex.exp_add, -ZMod.natCast_val, map_ofNat]
    exact (QStg.onSnd (P := ⊤) (P' := ⊤) hQ (.of_small reg) step.adj).iff (by simp) (by simp)

end Four

variable [Extra] {Q : QCtx}

section
variable {J J' : Q.par.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, Enc.Injective (J i)]
  [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Enumeration (J' i)] [∀ i, Enc (J' i)] [∀ i, Enc.Injective (J' i)]
  [∀ i, Fintype (J' i)] [∀ i, DecidableEq (J' i)] (hQ : Q.Ok) (hJ : PolyEnum Q.par J)
include hQ hJ

theorem QOp.hadDigits (l : ℕ) : QOp Q fun j => hadDigits l (J (Q.π j)) :=
  have hJ' : PolyEnum Q.all fun j => J (Q.π j) := hQ.poly hJ
  have one := QStg.step (kron_had hJ hQ)
  have all := QStg.eachFin (E := fun _ (_ : Fin l) => .step (piKron fun _ => Ket.had)) hQ
    (.const (UnaryNumber.mk l)) one.src
    one.tgt one.weakenPar
  have digitwise : QOp Q fun j => Crypto.piKron fun _ : Fin l => piKron fun _ : J (Q.π j) => Ket.had :=
    ((all.iff (by simp) fun _ _ => .rfl).qop (.pi (.fin (.const (UnaryNumber.mk l))) one.tgt.small)).congr fun _ =>
      Staged.mat_each ..
  digitwise.conj (.pi hJ' (.zmod (.const _)))
    (e := fun _ => digits l _)
    (.lam .const
      (.lam hJ'.weaken⁺ ((Poly.bits_ofNat (.const (UnaryNumber.mk l)) (.zmod_val (by poly))).app Poly.var.weaken)))
    (.lam hJ'.weaken ((Poly.const (2 ^ l)).zmod_natCast (.bits_val (.lam .const (by poly)))))

variable [Sixteenth] [Sixteenth.Ok] {e : Q.par.ι → ℕ} (he : PolyU Q.par e)
include he

section
variable {l : ℕ} {a : Q.par.ι → Fin l} (ha : Poly Q.par a) {k : ∀ i, J i} (hk : Poly Q.par k)
include ha hk
omit [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

private theorem QStg.gatePowers :
    QStg Q True ⊤ ⊤ fun j => gatePowers (Sixteenth.gate (e (Q.π j))) (a (Q.π j)) (k (Q.π j)) := by
  have place : PolyU Q.par fun i => (a i : ℕ) := ha.un_fin_val (.const l)
  have hQ' := hQ.round fun i => (a i : ℕ)
  have times : PolyU (Q.round fun i => (a i : ℕ)).par fun p => 2 ^ (3 + p.2.1.n - a p.1) :=
    .of_le ((Poly.const 2).nat_pow (((Poly.const (UnaryNumber.mk 3)).un_add Poly.var.un_n).un_sub place.weaken))
      (.const (UnaryNumber.mk 4)) fun p =>
        Nat.pow_le_pow_right two_pos (by have : p.2.1.n < a p.1 := p.2.2; omega : _ ≤ 2)
  have lower : Poly (Q.round fun i => (a i : ℕ)).par fun p => Fin.castLE (a p.1).2.le ⟨p.2.1.n, p.2.2⟩ :=
    .fin_mk Poly.var.un_n.toPoly
  have gate := Sixteenth.Ok.inverse hQ' hJ.weaken he.weaken ha.weaken lower
    (fun p => Fin.ne_of_val_ne (Nat.ne_of_gt p.2.2)) hk.weaken
  staged [Four.gatePowers]

end

/-- The Fourier transform of `(ℤ/2^l)^J`. -/
private theorem QStg.fourierBy (l : ℕ) : QStg Q True ⊤ ⊤ fun j =>
    ByBits.fourierBy (l := l) (J := J (Q.π j)) (Four.gatePowers (Sixteenth.gate (e (Q.π j)))) := by
  staged [ByBits.stg_fourierBy, gatePowers]

theorem QStg.fourierS (hJ' : PolyEnum Q.par J') :
    QStg Q True ⊤ ⊤ fun j => fourierS (Sixteenth.gate (e (Q.π j))) (J (Q.π j)) (J' (Q.π j)) := by
  staged [Four.fourierS, fourierBy]
  exacts [.bijection fun _ x => ((x.2.1, x.1), x.2.2), .bijection fun _ x => ((x.1, x.2.1), x.2.2)]

end

omit [Extra] in
theorem Poly.fstOf {Γ : Ctx} {n : Γ.ι → ℕ} (hn : PolyU Γ n) {g : ∀ i, V (n i + n i)} (hg : Poly Γ g) :
    Poly Γ fun i => fstOf (g i) := .lam (.fin hn) (hg.weaken.app (.fin_castAdd .var))

omit [Extra] in
theorem Poly.sndOf {Γ : Ctx} {n : Γ.ι → ℕ} (hn : PolyU Γ n) {g : ∀ i, V (n i + n i)} (hg : Poly Γ g) :
    Poly Γ fun i => sndOf (g i) := .lam (.fin hn) (hg.weaken.app (.fin_natAdd hn.toPoly.weaken .var))

section
variable {c b d n : Q.par.ι → ℕ} (hQ : Q.Ok) (hc : PolyU Q.par c) (hb : PolyU Q.par b) (hd : PolyU Q.par d)
include hQ hc hb hd

variable {R : Q.all.ι → Type} [∀ j, Enc (R j)] [∀ j, Enc.Injective (R j)] {rev : Prop}
  {T : ∀ j, Action (V (n (Q.π j) + n (Q.π j))) (R j)} (hT : Acting Q rev ⊤ T)
include hT

omit hQ [∀ j, Enc.Injective (R j)] in
private theorem QStg.onAll {g : ∀ j, Regs (c (Q.π j)) (b (Q.π j)) (d (Q.π j)) × ZMod 2 → V (n (Q.π j))}
    (hg : Poly (Q.on fun j => Regs (c (Q.π j)) (b (Q.π j)) (d (Q.π j)) × ZMod 2) fun p => g p.1 p.2.1) :
    QStg Q rev ⊤ ⊤ fun j => onAll (fun _ => T j) (g j) := by
  staged [Four.onAll, Acting.given]

/-- The representation of Proposition 37.12. -/
theorem Stab.Acting.stageAction {one : ∀ j, V (n (Q.π j))} (h1 : Poly Q.all one) :
    Acting Q rev ⊤ fun j => stageAction (c := c (Q.π j)) (b := b (Q.π j)) (d := d (Q.π j)) (one j) fun _ => T j := by
  refine ⟨hQ, hT.elt, by staged, ?_⟩
  staged [Four.stageAction, QStg.onAll, Poly.fstOf, Poly.sndOf]

end

variable {c b d n : Q.par.ι → ℕ} (hc : PolyU Q.par c) (hb : PolyU Q.par b) (hd : PolyU Q.par d)
  {R N : Q.all.ι → Type} [∀ j, Enc (R j)] [∀ j, Enc.Injective (R j)] [∀ j, Enc (N j)] [∀ j, Enc.Injective (N j)]
  {T : ∀ j, Action (V (n (Q.π j) + n (Q.π j))) (R j)}
  (hT : Acting Q True ⊤ T) (hN : Q.Reg N)
  {F : ∀ j, Staged (Fam (c (Q.π j)) (b (Q.π j)) (d (Q.π j)) × N j) (Fam (c (Q.π j)) (b (Q.π j)) (d (Q.π j)) × N j)}
  (hF : QStg Q True ⊤ ⊤ F) {φ : ∀ j, Sg (Fin (c (Q.π j))) (Fin (b (Q.π j))) → V (n (Q.π j))}
  (hφ : Poly (Q.on fun j => Sg (Fin (c (Q.π j))) (Fin (b (Q.π j)))) fun p => φ p.1 p.2.1)
include hc hb hd hT hN hF hφ

/-- Phase estimation on all factors. -/
private theorem QStg.estimateAll : QStg Q True ⊤ ⊤ fun j => estimateAll (F j) (φ j) fun _ => T j := by
  staged [Four.estimateAll, onAll, hadS, QOp.hadDigits]
  exacts [fun _ => mul_eq_one_comm.1 isUnitary_hadS, .bijection fun _ x => ((x.1.1, x.2), x.1.2)]

/-- The circuit `W_i`. -/
theorem QStg.stageCircuit [Extra.Had] : QStg Q True ⊤ ⊤ fun j => stageCircuit (F j) (φ j) fun _ => T j := by
  staged [Four.stageCircuit, estimateAll, selection]
  exact .bijection (fun _ x => ((arrangement.symm x.1, x.2.1), x.2.2))
    (fun _ x => by rw [show arrangement.symm (arrange x.1.1) = x.1.1 from arrangement.symm_apply_apply _])
    (fun _ x => by rw [show arrange (arrangement.symm x.1) = x.1 from arrangement.apply_symm_apply _])
    (by staged [Poly.arrange]) (by staged [Poly.arrange_symm])

end QL
