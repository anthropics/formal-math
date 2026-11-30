/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Four.System.Quad
import QL.P01.Four.System.PolySystem
public import QL.P01.Four.System.Numbers
import QL.LinAlg.Field.Rank
import QL.Quantum.Stages.Rules.Forms
public import QL.P01.FourSystems.Op
import QL.Num.ZMod.Basic

/-! # The circuits `W_i` (Construction 37.11); Step 2 of the proof of Proposition 37.12

Here `c = μ_c` and `b = μ_b`. -/

public section

namespace QL.Four

open Crypto Matrix QL.Ket QL.Sieve F2 QL.Stab
open scoped Kronecker

/-- PAPER. Construction 37.11: the subsets `A(o)` and `B(o)` of `𝓘` are disjoint. -/
theorem Pos.not_inA_and_inB {n m : ℕ} (o : Pos n m → ZMod 2) (c) : ¬ (inA o c ∧ inB o c) := by
  have key : ∀ j a : ZMod 2, j = 1 - a → j ≠ a := by decide
  rcases c with ⟨_ | _ | _ | _ | _ | _, j⟩ <;> simp [inA, inB]
  exact key _ _

open Pos

section Groups
variable {Γ : Type} [Group Γ] {n m : ℕ}

/-- `ι_o`: the component is `g` at the elements of `A(o)`, `g'` at those of `B(o)`, and `1` at the others. -/
@[expose] def iota (o : Pos n m → ZMod 2) : Γ × Γ →* (Pos n m × ZMod 2 → Γ) where
  toFun g c := if inA o c then g.1 else if inB o c then g.2 else 1
  map_one' := by ext; simp
  map_mul' g h := by
    ext c
    simp only [Pi.mul_apply]
    split_ifs <;> simp

/-- `Γ^(𝒫 × {0, 1}) = (Γ × Γ)^𝒫` -/
@[expose] def pairUp (Γ P : Type) [Group Γ] : (P × ZMod 2 → Γ) →* (P → Γ × Γ) where
  toFun g p := (g (p, 0), g (p, 1))
  map_one' := rfl
  map_mul' _ _ := rfl

end Groups

/-- PAPER. Construction 37.11: the circuit `W_i` acts on `w_W` registers. -/
theorem card_regs (c b d : ℕ) : Fintype.card (Regs c b d) = wW c b d := by
  simp [wW]; ring

set_option synthInstance.maxSize 512 in
instance (c b d : ℕ) : DecidableEq (Raw c b d) := inferInstance

variable {c b d : ℕ}

/-- The two arrangements of the qubits of the selection circuit. -/
@[expose] def arrangement : (Regs c b d → ZMod 2) × Anc c b d × ZMod 2 ≃ Raw c b d where
  toFun := arrange
  invFun x := (glue x.2.2.2.2.1.1 x.2.2.2.2.2.1.1 x.1 x.2.1 x.2.2.1 x.2.2.2.1, (x.2.2.2.2.1.2, x.2.2.2.2.2.1.2),
    x.2.2.2.2.2.2)
  left_inv x := Prod.ext (funext fun p => by rcases p with _ | _ | _ | _ | _ | _ <;> rfl) rfl
  right_inv _ := rfl

namespace Fam

variable (η : Fam c b d) (a₁ a₂ b₁ b₂ : V (c + d))

/-- The system on `Y` for `η` and the restrictions of `o` to the first four sets. -/
@[expose] def systemY : System (n₀ c b d) c b :=
  sysY η.δ η.v (d₀ (η.sumA₀ a₁ a₂ b₁ b₂) (η.sumB₀ a₁ a₂ b₁ b₂)) (f₀ (η.sumA₀ a₁ a₂ b₁ b₂) (η.sumB₀ a₁ a₂ b₁ b₂))

variable (y : V (n₀ c b d))

/-- Twice the right-hand side of the linear equations on `X`, where `y` is the restriction of `o` to `Y`. -/
@[expose] def twiceX : Fin c → ZMod 4 := numX η.δ (d₀ (η.sumA₀ a₁ a₂ b₁ b₂) (η.sumB₀ a₁ a₂ b₁ b₂)) y

/-- The system on `X`. -/
@[expose] def systemX : System (n₀ c b d) c b := sysX η.δ η.v (η.sumB₀ a₁ a₂ b₁ b₂) (η.twiceX a₁ a₂ b₁ b₂ y)

/-- The condition under which the flag qubit is set at the end. -/
@[expose] def Fails (f f' : ZMod 2) : Prop :=
  Bad (η.sumA₀ a₁ a₂ b₁ b₂) (η.sumB₀ a₁ a₂ b₁ b₂) (cols η.τ A₁) (cols η.τ A₂) (cols η.τ B₁) (cols η.τ B₂) (rhsA₁ η.τ)
    (rhsB₁ η.τ) (numA₂ η.τ a₁) (numB₂ η.τ b₁) (η.twiceX a₁ a₂ b₁ b₂ y) f f'

end Fam

/-- The states of the qubits for `A₁`, `A₂`, `B₁`, `B₂`, `Y` and `X` are prepared in this order; then the flag is
set. -/
@[expose] noncomputable def Fam.prepare (η : Fam c b d) : Matrix (Raw c b d) (Raw c b d) ℂ :=
  andThen (solOp (cols η.τ A₁) (rhsA₁ η.τ)) fun a₁ => andThen (solOp (cols η.τ A₂) (msb (numA₂ η.τ a₁))) fun a₂ =>
    andThen (solOp (cols η.τ B₁) (rhsB₁ η.τ)) fun b₁ => andThen (solOp (cols η.τ B₂) (msb (numB₂ η.τ b₁))) fun b₂ =>
      andThen ((η.systemY a₁ a₂ b₁ b₂).op d) fun y => andThen ((η.systemX a₁ a₂ b₁ b₂ y.1).op d) fun x =>
        flagIf (η.Fails a₁ a₂ b₁ b₂ y.1 y.2.2 x.2.2)

open Classical in
/-- The operator of the selection circuit of Construction 37.11 (`mat_selection`). -/
@[expose] noncomputable def Fam.select (η : Fam c b d) :
    Matrix ((Regs c b d → ZMod 2) × Anc c b d × ZMod 2) ((Regs c b d → ZMod 2) × Anc c b d × ZMod 2) ℂ :=
  if η.Matched then η.prepare.submatrix arrangement arrangement else 1 ⊗ₖ (1 ⊗ₖ flagIf True)

section
variable {Γ Y : Type} [Group Γ] [Fintype Y] [DecidableEq Y]

/-- The map `φ` on all factors. -/
@[expose] def allFactors (φ : Sg (Fin c) (Fin b) → Γ) (u : Fam c b d) (x : Regs c b d × ZMod 2) : Γ := φ (u.at x)

/-- The operator of the circuit `W_i` (Construction 37.11). The group `(Γ × Γ)^𝒫` acts by `Δ`, which is `Rep.pi Δ_p` in
the paper. Phase estimation on all factors is that for `V^𝓘 / V₃^𝓘`. -/
@[expose] noncomputable def stageOp (d : ℕ) (φ : Sg (Fin c) (Fin b) → Γ) (Δ : Representation (Regs c b d → Γ × Γ) Y) :
    Matrix (StageReg c b d Y) (StageReg c b d Y) ℂ :=
  associated (phaseOp (Δ.comp (pairUp Γ _)) (allFactors φ)) Fam.select

/-- The representation `∑ |o⟩⟨o| ⊗ Δ ∘ ι_o` of `Γ × Γ`. -/
@[expose] def stageRep (Δ : Representation (Regs c b d → Γ × Γ) Y) : Representation (Γ × Γ) (StageReg c b d Y) :=
  drawnRep _ _ (Δ.comp (pairUp Γ _)) iota

end

/-! ## Step 2 of the proof of Proposition 37.12 -/

section Digits
variable {ι : Type}

/-- `low` as an additive map. -/
@[expose] def lowHom (ι : Type) : (ι → ZMod 16) →+ ι → ZMod 4 :=
  .mk' low fun u v => funext fun t => (by decide : ∀ x y : ZMod 16, ((x + y).val : ZMod 4) = x.val + y.val) (u t) (v t)

/-- `v ↦ 4 v` -/
@[expose] def fourHom (ι : Type) : (ι → ZMod 4) →+ ι → ZMod 16 :=
  .mk' (fun v t => 4 * ((v t).val : ZMod 16)) fun u v => funext fun t =>
    (by decide : ∀ x y : ZMod 4, 4 * ((x + y).val : ZMod 16) = 4 * x.val + 4 * y.val) (u t) (v t)

theorem low_eq (v : ι → ZMod 16) : low v = lowHom ι v := rfl

theorem fourHom_quarter {v : ι → ZMod 16} (h : low v = 0) : fourHom ι (quarter v) = v := funext fun t =>
  (by decide : ∀ x : ZMod 16, (x.val : ZMod 4) = 0 → 4 * (((x.val / 4 : ℕ) : ZMod 4).val : ZMod 16) = x) _
    (congrFun h t)

/-- PAPER. To Construction 37.11: `low v = 0` says that `v ∈ 4 (ℤ/16)^ι`, and then `quarter v` is `v / 4`. -/
theorem low_eq_zero_iff {v : ι → ZMod 16} :
    (low v = 0 ↔ ∃ w, v = 4 • w) ∧ (low v = 0 → ∀ t, 4 * ((quarter v t).val : ZMod 16) = v t) :=
  have multiple : ∀ x : ZMod 16, ((4 • x).val : ZMod 4) = 0 := by decide
  ⟨⟨fun h => ⟨fun t => (quarter v t).val,
    funext fun t => by simpa [fourHom] using (congrFun (fourHom_quarter h) t).symm⟩,
    fun ⟨w, e⟩ => e ▸ funext fun t => multiple (w t)⟩, fun h => congrFun (fourHom_quarter h)⟩

theorem fourHom_eq_zero {v : ι → ZMod 4} : fourHom ι v = 0 ↔ v = 0 := by
  have key : ∀ x : ZMod 4, 4 * (x.val : ZMod 16) = 0 ↔ x = 0 := by decide
  exact funext_iff.trans ((forall_congr' fun t => key _).trans funext_iff.symm)

theorem low_fourHom (v : ι → ZMod 4) : low (fourHom ι v) = 0 := funext fun t =>
  (by decide : ∀ x : ZMod 4, ((4 * (x.val : ZMod 16)).val : ZMod 4) = 0) _

theorem add_add_self_eq_zero_iff {v w : ι → ZMod 4} : v + (w + w) = 0 ↔ lsb v = 0 ∧ lsb w = msb v := by
  have key : ∀ x y : ZMod 4, x + (y + y) = 0 ↔ (x.val : ZMod 2) = 0 ∧ (y.val : ZMod 2) = (x.val / 2 : ℕ) := by decide
  simp only [funext_iff, ← forall_and]
  exact forall_congr' fun t => key _ _

end Digits

/-- The amplitude of `y` in the uniform superposition of the solutions of `A y = r`. -/
@[expose] noncomputable def linAmp {m w : ℕ} (A : Matrix (Fin m) (Fin w) (ZMod 2)) (r : V m) (y : V w) : ℝ :=
  if A *ᵥ y = r then (√(Nat.card {z // A *ᵥ z = r}))⁻¹ else 0

namespace Fam

variable (η : Fam c b d) (o : Regs c b d → ZMod 2)

open Classical in
/-- The numbers `a(o, η)`: their squares are the products of the reciprocals of the numbers of solutions of the four
linear systems and of two numbers `r(y)` of Lemma 37.10. -/
@[expose] noncomputable def amp : ℝ :=
  if η.Matched then
    linAmp (cols η.τ A₁) (rhsA₁ η.τ) (o ∘ A₁) * linAmp (cols η.τ A₂) (msb (numA₂ η.τ (o ∘ A₁))) (o ∘ A₂) *
      linAmp (cols η.τ B₁) (rhsB₁ η.τ) (o ∘ B₁) * linAmp (cols η.τ B₂) (msb (numB₂ η.τ (o ∘ B₁))) (o ∘ B₂) *
      √((η.systemY (o ∘ A₁) (o ∘ A₂) (o ∘ B₁) (o ∘ B₂)).r d (o ∘ Y)) *
      √((η.systemX (o ∘ A₁) (o ∘ A₂) (o ∘ B₁) (o ∘ B₂) (o ∘ Y)).r d (o ∘ X))
  else 0

/-- The restrictions of `o` to `A₁`, `A₂`, `B₁`, `B₂` satisfy (37.1). -/
structure Linear (a₁ a₂ b₁ b₂ : V (c + d)) : Prop where
  onA₁ : cols η.τ A₁ *ᵥ a₁ = rhsA₁ η.τ
  onA₂ : cols η.τ A₂ *ᵥ a₂ = msb (numA₂ η.τ a₁)
  onB₁ : cols η.τ B₁ *ᵥ b₁ = rhsB₁ η.τ
  onB₂ : cols η.τ B₂ *ᵥ b₂ = msb (numB₂ η.τ b₁)

/-- `o` satisfies (37.2). -/
structure Mod4 : Prop where
  y : (η.systemY (o ∘ A₁) (o ∘ A₂) (o ∘ B₁) (o ∘ B₂)).IsSol (o ∘ Y)
  x : (η.systemX (o ∘ A₁) (o ∘ A₂) (o ∘ B₁) (o ∘ B₂) (o ∘ Y)).IsSol (o ∘ X)

/-- `η'(A) ≡ η'(B) ≡ 0 (mod 4)`, `η'(A) = η'(B)`, `η''(A) = η''(B) = 0`. -/
structure Balanced : Prop where
  lowA : low (η.sum (inA o)).1 = 0
  lowB : low (η.sum (inB o)).1 = 0
  eq : (η.sum (inA o)).1 = (η.sum (inB o)).1
  zeroA : (η.sum (inA o)).2 = 0
  zeroB : (η.sum (inB o)).2 = 0

/-- The set `ℰ`, in the first case and in the second. -/
@[expose] def InE (first : Bool) : Prop := if first then η.Matched else ∀ x, low (η.at x).1 = 0

private theorem ite_eq_smul {M : Type} [AddCommMonoid M] (a : ZMod 2) (x : M) :
    (if a = 1 then x else 0) = a.val • x := by
  obtain rfl | rfl := ZMod.two_cases a <;> simp [ZMod.val_one]

private theorem apply_eq {M : Type} [AddCommGroup M] (f : ZMod 2 → M) (a : ZMod 2) :
    f a = f 0 + a.val • (f 1 - f 0) ∧ f (1 - a) = f 1 - a.val • (f 1 - f 0) := by
  obtain rfl | rfl := ZMod.two_cases a <;> simp [ZMod.val_one]

/-- `η(A)`, by Table 37.1. -/
theorem sum_inA : η.sum (inA o) = ∑ p, η.at (Y p, o (Y p)) + ∑ p, η.at (X p, 1 - o (X p)) +
    ∑ p, (o (A₁ p)).val • η.at (A₁ p, 0) + ∑ p, (o (A₂ p)).val • (η.at (A₂ p, 0) + η.at (A₂ p, 1)) := by
  simp only [← ite_eq_smul]
  simp [sum, Finset.sum_filter, Fintype.sum_prod_type, inA, add_assoc, ite_and,
    ZMod.sum_univ_two fun j => η.at (A₂ _, j)]

/-- `η(B)`, by Table 37.1. -/
theorem sum_inB : η.sum (inB o) = ∑ p, η.at (X p, o (X p)) +
    ∑ p, (o (B₁ p)).val • η.at (B₁ p, 0) + ∑ p, (o (B₂ p)).val • (η.at (B₂ p, 0) + η.at (B₂ p, 1)) := by
  simp only [← ite_eq_smul]
  simp [sum, Finset.sum_filter, Fintype.sum_prod_type, inB, add_assoc, ite_and,
    ZMod.sum_univ_two fun j => η.at (B₂ _, j)]

theorem sumA₀_eq (a₁ a₂ b₁ b₂ : V (c + d)) : η.sumA₀ a₁ a₂ b₁ b₂ = ∑ p, η.at (Y p, 0) + ∑ p, η.at (X p, 1) +
    ∑ p, (a₁ p).val • η.at (A₁ p, 0) + ∑ p, (a₂ p).val • (η.at (A₂ p, 0) + η.at (A₂ p, 1)) := by
  exact η.sum_inA _

theorem sumB₀_eq (a₁ a₂ b₁ b₂ : V (c + d)) : η.sumB₀ a₁ a₂ b₁ b₂ = ∑ p, η.at (X p, 0) +
    ∑ p, (b₁ p).val • η.at (B₁ p, 0) + ∑ p, (b₂ p).val • (η.at (B₂ p, 0) + η.at (B₂ p, 1)) := by
  exact η.sum_inB _

theorem sum_inA_eq : η.sum (inA o) = η.sumA₀ (o ∘ A₁) (o ∘ A₂) (o ∘ B₁) (o ∘ B₂) +
    ∑ p, (o (Y p)).val • (η.at (Y p, 1) - η.at (Y p, 0)) - ∑ p, (o (X p)).val • (η.at (X p, 1) - η.at (X p, 0)) := by
  rw [sum_inA, sumA₀_eq, Finset.sum_congr rfl fun p _ => (apply_eq (fun j => η.at (Y p, j)) _).1,
    Finset.sum_congr rfl fun p _ => (apply_eq (fun j => η.at (X p, j)) _).2, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  simp only [Function.comp]
  abel

theorem sum_inB_eq : η.sum (inB o) = η.sumB₀ (o ∘ A₁) (o ∘ A₂) (o ∘ B₁) (o ∘ B₂) +
    ∑ p, (o (X p)).val • (η.at (X p, 1) - η.at (X p, 0)) := by
  rw [sum_inB, sumB₀_eq, Finset.sum_congr rfl fun p _ => (apply_eq (fun j => η.at (X p, j)) _).1,
    Finset.sum_add_distrib]
  simp only [Function.comp]
  abel

theorem lsb_numA₂ (a₁ : V (c + d)) : lsb (numA₂ η.τ a₁) = 0 ↔ cols η.τ A₁ *ᵥ a₁ = rhsA₁ η.τ := by
  rw [numA₂, lsb_eq, map_add, ← lsb_eq (∑ p, _ • _), lsb_sum_smul, map_add, map_sum, map_sum, add_eq_zero_iff_eq_neg,
    ZModModule.neg_eq_self]
  exact eq_comm

theorem lsb_numB₂ (b₁ : V (c + d)) : lsb (numB₂ η.τ b₁) = 0 ↔ cols η.τ B₁ *ᵥ b₁ = rhsB₁ η.τ := by
  rw [numB₂, lsb_eq, map_add, ← lsb_eq (∑ p, _ • _), lsb_sum_smul, map_sum, add_eq_zero_iff_eq_neg,
    ZModModule.neg_eq_self]
  exact eq_comm

theorem lsb_twiceX (a₁ a₂ b₁ b₂ : V (c + d)) (y : V (n₀ c b d)) :
    lsb (η.twiceX a₁ a₂ b₁ b₂ y) = 0 ↔ (η.systemY a₁ a₂ b₁ b₂).L *ᵥ y = (η.systemY a₁ a₂ b₁ b₂).l₀ := by
  rw [twiceX, numX, lsb_eq, map_add, ← lsb_eq (∑ p, _ • _), lsb_sum_smul, add_eq_zero_iff_eq_neg,
    ZModModule.neg_eq_self]
  exact eq_comm

variable {η o}

theorem Linear.of_ne_zero {a₁ a₂ b₁ b₂ : V (c + d)} (h₁ : linAmp (cols η.τ A₁) (rhsA₁ η.τ) a₁ ≠ 0)
    (h₂ : linAmp (cols η.τ A₂) (msb (numA₂ η.τ a₁)) a₂ ≠ 0) (h₃ : linAmp (cols η.τ B₁) (rhsB₁ η.τ) b₁ ≠ 0)
    (h₄ : linAmp (cols η.τ B₂) (msb (numB₂ η.τ b₁)) b₂ ≠ 0) : η.Linear a₁ a₂ b₁ b₂ :=
  ⟨(ite_ne_right_iff.1 h₁).1, (ite_ne_right_iff.1 h₂).1, (ite_ne_right_iff.1 h₃).1, (ite_ne_right_iff.1 h₄).1⟩

theorem InE.matched {first : Bool} (h : η.InE first) : η.Matched := by
  cases first
  exacts [fun p => (h _).trans (h _).symm, h]

/-- Modulo `4` we have `η'_(p,0) ≡ η'_(p,1) ≡ τ_p`. -/
theorem Matched.low_at (h : η.Matched) (p j) : low (η.at (p, j)).1 = η.τ p := by
  obtain rfl | rfl := ZMod.two_cases j
  exacts [rfl, (h p).symm]

theorem Matched.fourHom_δ (h : η.Matched) (p) : fourHom _ (η.δ p) = (η.at (p, 1)).1 - (η.at (p, 0)).1 :=
  fourHom_quarter (by rw [low_eq, map_sub, ← low_eq, ← low_eq, h, sub_self])

/-- The first line of (37.1) says that `η'(A) ≡ 0` modulo `4`. -/
theorem Matched.low_inA (h : η.Matched) : low (η.sum (inA o)).1 = 0 ↔
    cols η.τ A₁ *ᵥ (o ∘ A₁) = rhsA₁ η.τ ∧ cols η.τ A₂ *ᵥ (o ∘ A₂) = msb (numA₂ η.τ (o ∘ A₁)) := by
  rw [← lsb_numA₂, cols, ← lsb_sum_smul, ← add_add_self_eq_zero_iff, sum_inA, numA₂]
  simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, low_eq, map_add, map_sum, map_nsmul, smul_add,
    Finset.sum_add_distrib]
  simp only [← low_eq, h.low_at, Function.comp]

/-- The second line of (37.1) says that `η'(B) ≡ 0` modulo `4`. -/
theorem Matched.low_inB (h : η.Matched) : low (η.sum (inB o)).1 = 0 ↔
    cols η.τ B₁ *ᵥ (o ∘ B₁) = rhsB₁ η.τ ∧ cols η.τ B₂ *ᵥ (o ∘ B₂) = msb (numB₂ η.τ (o ∘ B₁)) := by
  rw [← lsb_numB₂, cols, ← lsb_sum_smul, ← add_add_self_eq_zero_iff, sum_inB, numB₂]
  simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, low_eq, map_add, map_sum, map_nsmul, smul_add,
    Finset.sum_add_distrib]
  simp only [← low_eq, h.low_at, Function.comp]

/-- If (37.1) holds, then `d₀` is defined. -/
theorem Matched.low_sub (h : η.Matched) {a₁ a₂ b₁ b₂ : V (c + d)} (l : η.Linear a₁ a₂ b₁ b₂) :
    low ((η.sumA₀ a₁ a₂ b₁ b₂).1 - (η.sumB₀ a₁ a₂ b₁ b₂).1) = 0 := by
  rw [low_eq, map_sub, ← low_eq, ← low_eq, sumA₀, sumB₀, h.low_inA.2 (by exact ⟨l.onA₁, l.onA₂⟩),
    h.low_inB.2 (by exact ⟨l.onB₁, l.onB₂⟩), sub_self]

/-- `Sol(η)` consists of the `o` that satisfy (37.1) and (37.2), by the formulas for `η'(A) - η'(B)`, `η''(A) + η''(B)`
and `η''(B)` (`difference`, `second_sum` and `second_B` in the proof). -/
theorem Matched.balanced_iff (h : η.Matched) :
    η.Balanced o ↔ η.Linear (o ∘ A₁) (o ∘ A₂) (o ∘ B₁) (o ∘ B₂) ∧ η.Mod4 o := by
  have lin : η.Linear (o ∘ A₁) (o ∘ A₂) (o ∘ B₁) (o ∘ B₂) ↔
      low (η.sum (inA o)).1 = 0 ∧ low (η.sum (inB o)).1 = 0 := by
    rw [h.low_inA, h.low_inB]
    exact ⟨fun l => ⟨⟨l.1, l.2⟩, l.3, l.4⟩, fun l => ⟨l.1.1, l.1.2, l.2.1, l.2.2⟩⟩
  have eq (l : η.Linear (o ∘ A₁) (o ∘ A₂) (o ∘ B₁) (o ∘ B₂)) : (η.sum (inA o)).1 = (η.sum (inB o)).1 ↔
      lsb (η.twiceX (o ∘ A₁) (o ∘ A₂) (o ∘ B₁) (o ∘ B₂) (o ∘ Y)) = 0 ∧ lsb (∑ p, (o (X p)).val • η.δ (X p)) =
        msb (η.twiceX (o ∘ A₁) (o ∘ A₂) (o ∘ B₁) (o ∘ B₂) (o ∘ Y)) := by
    have two (w : Fin c → ZMod 4) : w + w = -w - w := funext fun t => (by decide : ∀ x : ZMod 4, x + x = -x - x) _
    have difference :
        (η.sum (inA o)).1 - (η.sum (inB o)).1 = fourHom _ (η.twiceX (o ∘ A₁) (o ∘ A₂) (o ∘ B₁) (o ∘ B₂) (o ∘ Y) +
        (∑ p, (o (X p)).val • η.δ (X p) + ∑ p, (o (X p)).val • η.δ (X p))) := by
      rw [two, sum_inA_eq, sum_inB_eq, twiceX, numX, d₀]
      simp only [map_add, map_sub, map_neg, map_sum, map_nsmul, h.fourHom_δ, fourHom_quarter (h.low_sub l),
        Prod.fst_add, Prod.fst_sub, Prod.fst_sum, Prod.smul_fst, Function.comp]
      abel
    rw [← add_add_self_eq_zero_iff, ← fourHom_eq_zero, ← difference, sub_eq_zero]
  have second_B : (η.systemX (o ∘ A₁) (o ∘ A₂) (o ∘ B₁) (o ∘ B₂) (o ∘ Y)).f (o ∘ X) = (η.sum (inB o)).2 := by
    rw [sum_inB_eq, Prod.snd_add, Prod.snd_sum]; rfl
  have second_sum : (η.systemY (o ∘ A₁) (o ∘ A₂) (o ∘ B₁) (o ∘ B₂)).f (o ∘ Y) =
      (η.sum (inA o)).2 + (η.sum (inB o)).2 := by
    rw [sum_inA_eq, sum_inB_eq, ← Prod.snd_add, add_comm (η.sumB₀ ..), ← add_assoc, sub_add_cancel, add_right_comm,
      Prod.snd_add, Prod.snd_sum]; rfl
  simp only [lsb_twiceX, lsb_sum_smul] at eq
  refine ⟨fun s => ?_, fun ⟨l, s⟩ => ?_⟩
  · have l := lin.2 ⟨s.lowA, s.lowB⟩
    exact ⟨l, ⟨((eq l).1 s.eq).1, by rw [second_sum, s.zeroA, s.zeroB, add_zero]⟩, ((eq l).1 s.eq).2,
      second_B.trans s.zeroB⟩
  · have zB := second_B.symm.trans s.x.2
    exact ⟨(lin.1 l).1, (lin.1 l).2, (eq l).2 ⟨s.y.1, s.x.1⟩, by simpa [zB] using second_sum.symm.trans s.y.2, zB⟩

open Staged in
/-- The operator of the selection circuit. -/
theorem mat_selection (η : Fam c b d) : η.selection.mat.submatrix arrange arrange = η.select := by
  classical
  simp only [selection, mat_seq, mat_onSnd_const, mat_andThen, mat_given, System.mat_circuit, mat_solveIf, mat_flag,
    select, decide_eq_true_eq]
  by_cases run : η.Matched
  · simp only [run, not_true, flagIf_false, one_kronecker_one, Matrix.mul_one, ite_true, true_and]
    rfl
  · simp only [run, not_false_eq_true, false_and, flagIf_false, andThen_one, Matrix.one_mul, ite_false]
    ext ⟨o, ⟨y, x⟩, f⟩ ⟨o', ⟨y', x'⟩, f'⟩
    have same : o = o' ↔ o ∘ Pos.A₁ = o' ∘ Pos.A₁ ∧ o ∘ Pos.A₂ = o' ∘ Pos.A₂ ∧ o ∘ Pos.B₁ = o' ∘ Pos.B₁ ∧
        o ∘ Pos.B₂ = o' ∘ Pos.B₂ ∧ o ∘ Pos.Y = o' ∘ Pos.Y ∧ o ∘ Pos.X = o' ∘ Pos.X := by
      simp only [funext_iff, Sum.forall, Function.comp]
      tauto
    simp only [submatrix_apply, arrange, kroneckerMap_apply, one_apply, Prod.mk.injEq, same]
    grind

theorem isUnitary_select (η : Fam c b d) : IsUnitary η.select := by
  have : IsUnitary η.prepare := by
    iterate 4 refine isUnitary_andThen (isUnitary_solOp ..) fun _ => ?_
    iterate 2 refine isUnitary_andThen (System.isUnitary_op ..) fun _ => ?_
    exact isUnitary_flagIf _
  unfold select
  split
  · exact this.submatrix _
  · exact IsUnitary.one.kronecker (IsUnitary.one.kronecker (isUnitary_flagIf _))

theorem amp_nonneg : 0 ≤ η.amp o := by
  unfold amp linAmp
  positivity

/-- `a(o, η) = 0` for `o ∉ Sol(η)`. -/
theorem balanced_of_amp_ne_zero (hd : 1 ≤ d) (h : η.amp o ≠ 0) : η.Balanced o := by
  have sol {s : System (n₀ c b d) c b} {y} (h : √(s.r d y) ≠ 0) : s.IsSol y :=
    by_contra fun h' => h (by rw [(system.bound (n := n₀ c b d) hd le_rfl s y).2 h', Real.sqrt_zero])
  classical
  obtain ⟨hm, h⟩ := ite_ne_right_iff.1 h
  simp only [mul_ne_zero_iff] at h
  obtain ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, hY⟩, hX⟩ := h
  exact hm.balanced_iff.2 ⟨.of_ne_zero h₁ h₂ h₃ h₄, sol hY, sol hX⟩

private theorem _root_.QL.Four.System.flagged (hd : 1 ≤ d) (s : System (n₀ c b d) c b) :
    Flagged (s.op d *ᵥ ket 0) fun y => √(s.r d y) := by
  simpa only [System.mat_circuit, ite_true] using (system.state (n := n₀ c b d) hd le_rfl s).2

/-- The selection circuit has the amplitudes `a(o, η)` where the flag qubit is `0`. -/
theorem flagged_select (hd : 1 ≤ d) (η : Fam c b d) : Flagged (η.select *ᵥ ket 0) η.amp := by
  refine flagged_iff.2 fun o x => ?_
  by_cases h : η.Matched
  swap
  · simp [select, amp, h, kronecker_mulVec_tensorOfTwo, tensorOfTwo_apply, ← Prod.mk_zero_zero, ← tensorOfTwo_single,
      flagIf, funMatrix_apply]
  have lin {m w : ℕ} {A : Matrix (Fin m) (Fin w) (ZMod 2)} {r} (h : ∃ z, A *ᵥ z = r) (y) :
      (solOp A r *ᵥ ket 0) y = linAmp A r y := by
    by_cases hy : A *ᵥ y = r <;> simp [solOp_mulVec h, uniformOn, linAmp, Pi.single_apply, hy, Fintype.card_subtype]
  have zero : ket 0 ∘ (arrangement (c := c) (b := b) (d := d)).symm =
      tensorOfTwo (ket 0) (tensorOfTwo (ket 0) (tensorOfTwo (ket 0) (tensorOfTwo (ket 0) (tensorOfTwo (ket 0)
      (tensorOfTwo (ket 0) (ket 0)))))) := by
    simp only [tensorOfTwo_single]
    exact funext fun x => (Pi.single_apply ..).trans ((if_congr arrangement.symm_apply_eq rfl rfl).trans
      (Pi.single_apply ..).symm)
  obtain ⟨⟨z, f⟩, z', f'⟩ := x
  rw [select, ite_eq_left h, submatrix_mulVec_equiv, zero, prepare, Function.comp_apply,
    show arrangement (o, ((z, f), z', f'), 0) = (o ∘ A₁, o ∘ A₂, o ∘ B₁, o ∘ B₂, (o ∘ Y, z, f), (o ∘ X, z', f'), 0)
      from rfl]
  simp only [andThen_mulVec, flagIf_ket_zero]
  by_cases bad : η.Fails (o ∘ A₁) (o ∘ A₂) (o ∘ B₁) (o ∘ B₂) (o ∘ Y) f f'
  · simp only [bad, ite_true, mul_zero]
    refine (ite_eq_right_iff.2 fun h₀ => Complex.ofReal_eq_zero.2 (by_contra fun ne => ?_)).symm
    obtain ⟨⟨-, rfl⟩, -, rfl⟩ : (z = 0 ∧ f = 0) ∧ z' = 0 ∧ f' = 0 := by simpa using h₀
    obtain ⟨l, s⟩ := h.balanced_iff.1 (balanced_of_amp_ne_zero hd ne)
    simp only [Fails, Bad, ne_eq, lsb_numA₂, lsb_numB₂, lsb_twiceX, l.onA₁, l.onB₁, s.y.1, h.low_sub l, not_true,
      zero_ne_one, or_self, false_or, or_false] at bad
    rcases bad with e | e | e | e
    exacts [e ⟨_, l.onA₁⟩, e ⟨_, l.onA₂⟩, e ⟨_, l.onB₁⟩, e ⟨_, l.onB₂⟩]
  · rw [ite_eq_right bad]
    simp only [Fails, Bad, not_or, not_not] at bad
    obtain ⟨-, -, -, -, h₁, h₂, h₃, h₄, hf, hf'⟩ := bad
    rw [f.two_cases.resolve_right hf, f'.two_cases.resolve_right hf', lin h₁, lin h₂, lin h₃, lin h₄,
      flagged_iff.1 (System.flagged hd _), flagged_iff.1 (System.flagged hd _), amp, ite_eq_left h]
    by_cases hz : z = 0 <;> by_cases hz' : z' = 0 <;> simp [hz, hz', mul_assoc]

/-- A linear system of rank at most `w - k` in `w` unknowns has no solution or at least `2^k` solutions. -/
private theorem linAmp_sq_le {m w k : ℕ} {A : Matrix (Fin m) (Fin w) (ZMod 2)} (hk : k + A.rank ≤ w) (r y) :
    linAmp A r y ^ 2 ≤ 2 ^ (-k : ℤ) := by
  unfold linAmp
  split_ifs with h
  · rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), natCard_solutions ⟨y, h⟩, Nat.card_zmod,
      Fintype.card_fin, _root_.zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    gcongr
    exacts [one_le_two, Nat.le_sub_of_add_le hk]
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity

/-- `a(o, η)²` is at most `2^(-4d) 2^(2 (μ_c + 2 μ_b - n₀))` in the first case and
`2^(-4 (μ_c + d)) 2^(2 (μ_c + 2 μ_b - n₀))` in the second, where all `τ_p` vanish; this is `𝖼`, by (37.3). -/
theorem InE.amp_sq_le {first : Bool} (hd : 1 ≤ d) (h : η.InE first) :
    η.amp o ^ 2 ≤ 2 ^ (((if first then 6 * c + 4 * b else 2 * c + 4 * b : ℕ) : ℤ) - wW c b d) := by
  have sys (s : System (n₀ c b d) c b) (y) : √(s.r d y) ^ 2 ≤ 2 ^ ((c + 2 * b : ℤ) - n₀ c b d) := by
    rw [Real.sq_sqrt (System.r_nonneg y)]
    by_cases hy : s.IsSol y
    · exact ((system.bound (n := n₀ c b d) hd le_rfl s y).1 hy).2
    · exact ((system.bound (n := n₀ c b d) hd le_rfl s y).2 hy).trans_le (by positivity)
  have lin (f) (r y) : linAmp (cols η.τ f) r y ^ 2 ≤ 2 ^ (-(if first then d else c + d : ℕ) : ℤ) := by
    refine linAmp_sq_le ?_ r y
    cases first
    · rw [show cols η.τ f = 0 from Matrix.ext fun t p => by simp [cols, τ, h _, lsb]]
      simp
    · exact (add_comm ..).trans_le (Nat.add_le_add_right (cols η.τ f).rank_le_height d)
  calc η.amp o ^ 2 ≤ 2 ^ (-4 * (if first then d else c + d : ℕ) : ℤ) * 2 ^ (2 * ((c + 2 * b : ℤ) - n₀ c b d)) := by
        rw [amp, ite_eq_left h.matched]
        simp only [mul_pow]
        grw [lin, lin, lin, lin, sys, sys]
        simp only [← zpow_add₀ (two_ne_zero' ℝ)]
        exact le_of_eq (congrArg _ (by ring))
    _ = _ := by
        rw [← zpow_add₀ two_ne_zero]
        refine congrArg _ ?_
        cases first <;> simp [wW] <;> ring

/-- The circuit `W_i` of Construction 37.11 is unitary. -/
theorem isUnitary_stageOp {Γ Y : Type} [Group Γ] [Fintype Y] [DecidableEq Y] (φ : Sg (Fin c) (Fin b) → Γ)
    (Δ : Representation (Regs c b d → Γ × Γ) Y) : IsUnitary (stageOp d φ Δ) :=
  isUnitary_associated (isUnitary_phaseOp ..) Fam.isUnitary_select

end Fam

end QL.Four
