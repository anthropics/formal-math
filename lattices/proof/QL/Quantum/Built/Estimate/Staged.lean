/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Estimate.Basic
public import QL.Quantum.Uniform.Template.Calls
import QL.Num.ZMod.Basic
import QL.Quantum.Stages.Rules.Forms

/-! # Amplitude estimation as a template, stage by stage (P03 Fact A.3, the circuit) -/

public section

namespace QL

open Crypto Matrix Ket Staged Quantum
open scoped Kronecker

/-- The bound is the number of calls, and there are at most `k` tests and exchanges for each. -/
abbrev Tally.exact (k : ℕ) : Tally := .only false ⊓ .tests k

namespace AE

section Reflections

variable {X W : Type} [Fintype X] [DecidableEq X] [Fintype W] [DecidableEq W] (c : X → Bool) (zero : W)
  {C : Staged (X × Bool) (X × Bool)} {d : X × Bool → ℂ}

/-- Hadamard, NOT, Hadamard: the sign of the bit. -/
private theorem mat_sign : (step had ⨾ map (· + 1) ⨾ step had).mat = diagonal fun u => (F2.sgn u : ℂ) := by
  have half := Crypto.inv_sqrt_two_mul_self
  have two : (1 + 1 : ZMod 2) = 0 := rfl
  ext x y
  obtain rfl | rfl := ZMod.two_cases x <;> obtain rfl | rfl := ZMod.two_cases y <;>
    simp [mul_apply, funMatrix_apply, had, ZMod.sum_univ_two, two] <;> grind

/-- The ancilla qubit keeps its content. -/
private theorem mat_marked :
    (writes (fun x => ((bif c x then 1 else 0 : ZMod 2), x)) (·.1) ⨾ beside (step had ⨾ map (· + 1) ⨾ step had)).mat =
      funMatrix (fun x => (bif c x then 1 else 0, x)) * diagonal fun x => bif c x then (-1 : ℂ) else 1 := by
  ext p x
  rw [mat_seq, mat_beside, mat_sign, mat_writes, mul_funMatrix_apply, mul_diagonal, funMatrix_apply, ← diagonal_one,
    diagonal_kronecker_diagonal, diagonal_apply]
  split <;> cases h : c x <;> simp [*]

private theorem mat_reflection [Enc X] : (reflection c).mat = diagonal fun x => bif c x then -1 else 1 := by
  rw [reflection, mat_tidy, mat_seq, mat_settled, mat_marked, mat_adj, mat_writes, ← Matrix.mul_assoc,
    funMatrix_isometry fun _ _ e => congrArg Prod.snd e, Matrix.one_mul]

/-- The ancilla qubit returns to `|0⟩`. -/
private theorem mat_flagged (hC : C.mat = diagonal d) :
    let test := map fun p : (X × Bool) × (Fin 1 → W) => ((p.1.1, p.1.2 ^^ decide (p.2 0 = zero)), p.2)
    (beside (map (·, false)) ⨾ test ⨾ beside (holds (enc ·.2) ⨾ C) ⨾ test).mat =
      funMatrix (fun q => ((q.1, false), q.2)) * diagonal fun q => d (q.1, decide (q.2 0 = zero)) := by
  ext p q
  simp only [mat_beside, ↓mat_holds_seq, mat_seq, mat_map, hC]
  rw [funMatrix_kronecker_one, ← diagonal_one, diagonal_kronecker_diagonal]
  simp [mul_funMatrix_apply, funMatrix_apply]

private theorem mat_tested (hC : C.mat = diagonal d) :
    (tested zero C).mat = diagonal fun q => d (q.1, decide (q.2 0 = zero)) := by
  rw [tested, mat_seq, mat_settled, mat_flagged zero hC, mat_beside, mat_adj, mat_map, ← conjTranspose_one,
    ← conjTranspose_kronecker, funMatrix_kronecker_one, ← Matrix.mul_assoc,
    funMatrix_isometry fun _ _ e => by simpa [Prod.ext_iff] using e, Matrix.one_mul]

end Reflections

section Law

variable {S W N : Type} [Fintype N] [DecidableEq N] [Enc N] {l : ℕ}
  {C : Staged (S × (Fin 1 → W)) (S × (Fin 1 → W))} {A : Matrix (S × W) (S × W) ℂ} {s₀ : S} {zero : W} {good : S → Bool}

/-- The registers of the text and those of the operators. -/
private def regroup (X S W : Type) : (X × S) × (Fin 1 → W) ≃ X × S × W :=
  (Equiv.prodAssoc ..).trans ((Equiv.refl X).prodCongr ((Equiv.refl S).prodCongr (.funUnique ..)))

private theorem ctl_atReg {X : Type} [DecidableEq X] (U : Matrix (S × W) (S × W) ℂ) :
    (Hole.ctl fun _ : X => Hole.atReg (0 : Fin 1) U) = (ctl fun _ => U).submatrix (regroup X S W) (regroup X S W) := by
  ext p q
  simp [Hole.ctl, Ket.ctl, Hole.atReg, regroup, Fin.eq_zero, Prod.map]

private theorem ctl_diagonal [DecidableEq S] {X : Type} [DecidableEq X] (d : X → S → ℂ) :
    (ctl fun x => diagonal (d x)) = diagonal fun p : X × S => d p.1 p.2 := by
  ext ⟨x, s⟩ ⟨x', s'⟩
  by_cases h : x = x' <;> simp [Ket.ctl, diagonal_apply, h]

private theorem mat_iteration [DecidableEq S] [DecidableEq W] [Enc S] [Fintype W] [Fintype S]
    (hC : C.mat = Hole.atReg 0 A) (b : ℕ) :
    (iteration (N := N) (l := l) C (aboutBad good b) (aboutZero s₀ zero b)).mat =
      (ctl fun x : Ctl l × N => iterate A (s₀, zero) (fun s => good s.1) ((x.1 0).val.testBit b)).submatrix
        (regroup ..) (regroup ..) := by
  have adj : (Hole.atReg (0 : Fin 1) A)ᴴ = Hole.atReg 0 Aᴴ := by ext; simp [Hole.atReg, Fin.eq_zero]
  have zero' : (tested zero (reflection fun x : ((Ctl l × N) × S) × Bool =>
      (x.1.1.1 0).val.testBit b && !(decide (x.1.2 = s₀) && x.2))).mat =
      (ctl fun x => about (s₀, zero) ((x.1 0).val.testBit b)).submatrix (regroup ..) (regroup ..) := by
    simp only [mat_tested zero (mat_reflection _), about, ctl_diagonal, submatrix_diagonal_equiv]
    exact congrArg _ (funext fun x => by simp [regroup, imp_iff_not_or])
  have flag : (reflection fun x : (Ctl l × N) × S => (x.1.1 0).val.testBit b && good x.2).mat ⊗ₖ
      (1 : Matrix (Fin 1 → W) _ ℂ) =
      (ctl fun x => sign (fun s => good s.1) ((x.1 0).val.testBit b)).submatrix (regroup ..) (regroup ..) := by
    simp only [mat_reflection, sign, ctl_diagonal, submatrix_diagonal_equiv, ← diagonal_one,
      diagonal_kronecker_diagonal, mul_one]
    exact congrArg _ (funext fun x => by simp [regroup])
  simp only [iteration, aboutBad, aboutZero, mat_seq, mat_guided, mat_adj, mat_beside, hC, adj, ctl_atReg, zero', flag,
    submatrix_mul_equiv, ctl_mul, iterate]

/-- The law of the outcome, if the circuit `E` applies `F` up to a global phase. -/
theorem hasLaw_circuit [DecidableEq S] [DecidableEq W] [Enc S] [Fintype W] [Fintype S] [Zero N]
    (hC : C.mat = Hole.atReg 0 A) (hA : IsUnitary A) {φ : W → ℂ} (one : nsq φ = 1)
    {E : Staged (Ctl l × N) (Ctl l × N)} {F} (hE : ∃ c : ℂ, ‖c‖ = 1 ∧ E.mat = c • F) (hF : IsUnitary F) :
    haveI : Nonempty S := ⟨s₀⟩
    haveI : Nonempty W := ⟨zero⟩
    (circuit C s₀ zero good E).HasLaw φ ((born (op F A (s₀, zero) (fun s => good s.1) *ᵥ
      tensorOfTwo (ket (0, 0)) (tensorOfTwo (ket s₀) φ))).map fun x => x.1.1 0) := by
  have : Nonempty S := ⟨s₀⟩
  have : Nonempty W := ⟨zero⟩
  obtain ⟨c, hc, hE⟩ := hE
  set ψ := op F A (s₀, zero) (fun s => good s.1) *ᵥ tensorOfTwo (ket (0, 0)) (tensorOfTwo (ket s₀) φ) with hψ'
  have hψ : nsq ψ = 1 := by
    rw [nsq_mulVec_of_isometry _ (isUnitary_op hF hA)]
    simp [one]
  rw [← op_smul hc, ← hE] at hψ'
  have left (G : Matrix (Ctl l × N) (Ctl l × N) ℂ) : (ctl fun _ : S => G).submatrix Prod.swap Prod.swap ⊗ₖ
      (1 : Matrix (Fin 1 → W) (Fin 1 → W) ℂ) = (G ⊗ₖ (1 : Matrix (S × W) (S × W) ℂ)).submatrix (regroup ..)
        (regroup ..) := by
    ext p q
    simp [Ket.ctl, regroup, Matrix.one_apply, funext_iff, Fin.forall_fin_one, Prod.ext_iff, ite_and]
    grind
  have power (U : Matrix ((Ctl l × N) × S × W) ((Ctl l × N) × S × W) ℂ) k :
      (prodRev fun _ : Fin k => U) = U ^ k := by simp [prodRev]
  have state : Caller.after (T := (Ctl l × N) × S) (circuit C s₀ zero good E).circuit φ =
      funMatrix (regroup ..).symm *ᵥ ψ := by
    have first (G : Matrix (Ctl l × N) (Ctl l × N) ℂ) : (ctl fun _ => A) * G ⊗ₖ 1 = G ⊗ₖ A := by
      ext ⟨_, _⟩ ⟨_, _⟩
      simp [Ket.ctl, mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_comm]
    have start : (funMatrix (fun _ : Unit => ((0, 0), s₀)) ⊗ₖ (1 : Matrix (Fin 1 → W) (Fin 1 → W) ℂ)) *ᵥ
        (fun p => tensorOfFamily (fun _ => φ) p.2) = tensorOfTwo (ket (0, 0)) (tensorOfTwo (ket s₀) φ) ∘
          regroup (Ctl l × N) S W := by
      funext ⟨⟨x, s⟩, w⟩
      simp [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, funMatrix_apply, tensorOfFamily_apply, regroup,
        tensorOfTwo_apply, Pi.single_apply, ite_and]
      grind
    simp only [circuit, frame, Caller.born, Caller.after, mat_settled, mat_seq, mat_beside, mat_guided, mat_onFst,
      mat_adj, mat_iter, mat_iteration hC, hC, ctl_atReg, ← prodRev_submatrix, power, left, mat_map]
    rw [← Matrix.mul_one (1 : Matrix (Fin 1 → W) (Fin 1 → W) ℂ), mul_kronecker_mul, left, ← Matrix.mul_assoc,
      submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv, ← mulVec_mulVec, start, submatrix_mulVec_equiv,
      funMatrix_mulVec (Equiv.apply_symm_apply _) (Equiv.symm_apply_apply _), Matrix.mul_assoc _ (ctl _), first]
    simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, hψ']
    rfl
  have law := Caller.HasLaw.read (T := (Ctl l × N) × S) ((congrArg nsq state).trans
    ((nsq_mulVec_of_isometry _ (funMatrix_isometry (Equiv.injective _)) _).trans hψ)) fun x => x.1.1 0
  rwa [state, born_funMatrix (Equiv.injective _) hψ, PMF.map_comp] at law

end Law

/-- Tests of the hidden registers are allowed unless another mode is named. -/
instance : Fact HMode.all.allow := ⟨trivial⟩

variable [HMode] [Phase] [Among] [tests : Fact HMode.allow] {Q : QCtx} {a o N c l : Q.par.ι → ℕ}
  {B : Q.all.ι → Type} [∀ j, Enc (B j)] [∀ j, Enc.Injective (B j)]
  [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)] {r₀ : ∀ j, B j} {g : ∀ j, B j → Bool}
  {A : ∀ (𝓑 : Plug) j, Staged (B j × 𝓑.Regs 1) (B j × 𝓑.Regs 1)} [∀ 𝓑 : Plug, DecidableEq 𝓑.T]
  {M : Q.all.ι → Type} [∀ j, Enc (M j)] [∀ j, Enc.Injective (M j)] [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]

omit tests [∀ j, Enc.Injective (B j)] [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)] [∀ 𝓑 : Plug, DecidableEq 𝓑.T] in
private theorem idle {tight} (h : HStg Q False a o N c (fun _ => 1) (.when ⊤) (.when ⊤) A tight) {C : Q.all.ι → Type}
    [∀ j, Enc (C j)] [∀ j, Enc.Injective (C j)] (hC : Q.Reg C) : HStg Q False a o (fun i => N i + 1 + 1) c (fun _ => 1)
      (.when (A := fun j => C j × B j) ⊤) (.when (A := fun j => C j × B j) ⊤)
      (fun 𝓑 j => guided fun _ : C j => A 𝓑 j) tight := by
  have inner := HStg.guided (A := B) (B := B) (P := fun _ _ => ⊤) (P' := fun _ _ => ⊤) (N := fun i => N i + 1)
    (a := a) (o := o) (c := c) (r := fun _ => 1) (C := fun 𝓑 j _ => A 𝓑 j) h.ok (.of_small hC) (h.weaken hC)
  exact inner.codes (fun _ _ _ => by simp [Codes.when]) fun _ _ _ => by simp [Codes.when]

section
variable {X : Q.all.ι → Type} [∀ j, Enc (X j)] [∀ j, Enc.Injective (X j)] [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
  (hQ : Q.Ok) (hX : Q.Reg X)
include hQ hX

omit [HMode] [Among] tests [∀ 𝓑 : Plug, DecidableEq 𝓑.T] in
private theorem stg_reflection {c : ∀ j, X j → Bool} (hc : Poly (Q.on X) fun p => c p.1 p.2.1) :
    QStg Q False ⊤ ⊤ fun j => reflection (c j) := by
  let mark j (x : X j) : ZMod 2 × X j := (bif c j x then 1 else 0, x)
  have poly : Poly (Q.on X) fun p => mark p.1 p.2.1 := by poly
  have compute : QStg Q False ⊤ ⊤ fun j => .map (mark j) :=
    .injection (fun _ => Prod.snd) (fun _ _ => rfl) poly
  have uncompute : QStg Q True ⊤ (fun j y => y = mark j y.2) fun j => .map (mark j) :=
    .map hQ (by staged) (by staged) (fun _ => Prod.snd) poly Poly.var.snd
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun _ _ y e =>
        ⟨y.2, trivial, fun _ => ⟨congrArg Prod.snd, fun e' => e' ▸ e.symm⟩⟩
  have not : QStg Q False ⊤ ⊤ fun _ => .map fun u : ZMod 2 => u + 1 :=
    .involution hQ (by staged) (Poly.var.bit_small.zmod_add (.const 1)) fun _ u => by revert u; decide
  have gates := ((QStg.step (.had hQ)).seq (not.seq (.step (.had hQ)))).before_all hX
  have marked := (compute.writes (v := fun _ => Prod.fst) [false] fun _ _ _ => rfl).seq gates
  have occurs j y : (∃ x, (funMatrix (mark j) * diagonal fun x => bif c j x then (-1 : ℂ) else 1) y x ≠ 0) ↔
      y = mark j y.2 := by
    refine ⟨fun ⟨x, ne⟩ => ?_, fun e => ⟨y.2, ?_⟩⟩
    · obtain rfl : y = mark j x := by_contra fun off => ne (by simp [funMatrix_apply, off])
      rfl
    · cases h : c j y.2 <;> simp [funMatrix_apply, ← e, h]
  have settled := marked.settled.iff (P₁ := ⊤) (P₁' := fun j y => y = mark j y.2) (fun _ _ => .rfl) fun j y => by
    rw [← occurs, ← mat_marked]
    exact (and_iff_right trivial).trans (exists_congr fun _ => and_iff_right trivial)
  exact (settled.seq (uncompute.writes (v := fun _ => Prod.fst) [false] fun _ _ _ => rfl).adj).tidy

/-- Two tests and no call. -/
private theorem stg_tested {C : ∀ j, Staged (X j × Bool) (X j × Bool)} {d : ∀ j, X j × Bool → ℂ}
    (h : QStg Q False ⊤ ⊤ C) (hC : ∀ j, (C j).mat = diagonal (d j)) :
    HStg Q False a o (fun _ => 7) (fun _ => 2) (fun _ => 1) (.when ⊤) (.when ⊤) (fun 𝓑 j => tested 𝓑.blank (C j))
      .idle := by
  have fresh : QStg Q False ⊤ ⊤ fun j => .map fun x : X j => (x, false) := .injection fun _ => Prod.fst
  have release : QStg Q True ⊤ (fun _ y => y.2 = false) fun j => .map fun x : X j => (x, false) :=
    .map hQ (by staged) (by staged) (fun _ => Prod.fst) (by poly) Poly.var.fst
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun _ _ y e =>
        ⟨y.1, trivial, fun _ => ⟨congrArg Prod.fst, fun e' => Prod.ext e' e.symm⟩⟩
  have test : HStg Q False a o (fun _ => 3) (fun _ => 1) (fun _ => 1) (.when ⊤) (.when ⊤) (fun 𝓑 j => .map
      fun p : (X j × Bool) × (Fin 1 → 𝓑.T) => ((p.1.1, p.1.2 ^^ decide (p.2 0 = 𝓑.blank)), p.2)) .idle := by
    refine (idle (.test (c := fun _ => 1) (tight := .idle) hQ (.const _) (k := fun _ => 0) (.const _) tests.out
      fun _ => ⟨rfl, le_rfl⟩) hX).fused.congr
      fun 𝓑 j => congrArg _ ?_
    ext q p
    simp [Hole.ctl, Ket.ctl, funMatrix_apply, Prod.ext_iff, and_assoc, ite_and]
  have served := (QStg.holdsCopy hQ h.src (v := fun _ x => enc x.2) Poly.var.snd).seq h
  refine (((HStg.small fresh (tight := _)).seq (test.seq ((HStg.small served (tight := _)).seq test))).settled
    (fun _ _ u => ?_) (fun 𝓑 j p q ne _ => ?_)).seq (.small release.adj (tight := _))
      |>.steps (.const 2) (fun _ => by omega) fun _ => by omega
  · by_cases u.2 = false <;> simp [Codes.when, *]
  · have : Fintype 𝓑.T := .ofInjective _ 𝓑.emb.injective
    rw [mat_flagged _ (hC j), mul_diagonal, funMatrix_apply] at ne
    obtain rfl : q = ((p.1, false), p.2) := by_contra fun off => ne (by simp [off])
    simp [Codes.when]

end

private theorem stg_iteration (h : HStg Q True a o N c (fun _ => 1) (.when ⊤) (.when ⊤) A (.exact 0))
    (pos : ∀ i, 1 ≤ c i) (hB : Q.Reg B)
    (hM : Q.Reg M) (hl : PolyU Q.par l) (h₀ : Poly Q.all r₀) (hg : Poly (Q.on B) fun p => g p.1 p.2.1) {b : Q.all.ι → ℕ}
    (hb : PolyU Q.all b) : HStg Q False a o (fun i => 2 * N i + 9) (fun i => 2 * c i) (fun _ => 1) (.when ⊤) (.when ⊤)
      (fun 𝓑 j => iteration (N := M j) (l := l (Q.π j)) (A 𝓑 j) (aboutBad (g j) (b j)) (aboutZero (r₀ j) 𝓑.blank (b j)))
      (.exact 1) := by
  have hQ := h.ok
  let C j := Ctl (l (Q.π j)) × M j
  have hC : Q.Reg C := by staged [C]
  have reg : Q.Reg fun j => C j × B j := hC.prod hB
  have bit : Poly (Q.on fun j => C j × B j) fun p => (p.2.1.1.1 0).val.testBit (b p.1) :=
    (Poly.app (δ := fun _ _ => ZMod _) Poly.var.fst.fst (.const 0)).zmod_val.nat_testBit hb.toPoly.weaken
  have hg' : Poly (Q.on fun j => C j × B j) fun p => g p.1 p.2.1.2 :=
    hg.feed (f := g) Ctx.Le.refl.ext Poly.var.snd fun _ => trivial
  have flag := stg_reflection hQ reg (c := fun j x => (x.1.1 0).val.testBit (b j) && g j x.2) (bit.bool_and hg')
  have bit' : Poly (Q.on fun j => (C j × B j) × Bool) fun p => (p.2.1.1.1.1 0).val.testBit (b p.1) :=
    bit.feed (f := fun j (x : C j × B j) => (x.1.1 0).val.testBit (b j)) Ctx.Le.refl.ext Poly.var.fst fun _ => trivial
  have zero := stg_reflection hQ (reg.prod .bool)
    (c := fun j x => (x.1.1.1 0).val.testBit (b j) && !(decide (x.1.2 = r₀ j) && x.2)) (by poly)
  have last := (stg_tested hQ reg zero fun _ => mat_reflection _).seqFree (tight'' := .exact 2) (idle h.oneWay hC)
    fun i u v ⟨free, (two : u.2.1 ≤ 2)⟩ ⟨calls, (tests : v.2.1 ≤ 0 * c i)⟩ => ⟨free,
      (congrArg₂ (· + ·) free calls).trans (zero_add _), show u.2.1 + v.2.1 ≤ 2 * c i by linarith [pos i]⟩
  have both := (idle h.adj hC).seqWith (tight'' := .exact 1) last
    fun i u v ⟨calls, (tests : u.2.1 ≤ 0 * c i)⟩ ⟨calls', (tests' : v.2.1 ≤ 2 * c i)⟩ =>
      ⟨(congrArg₂ (· + ·) calls calls').trans (Pi.single_add ..).symm, show u.2.1 + v.2.1 ≤ 1 * (c i + c i) by omega⟩
  exact ((HStg.small flag (tight := _)).seq both).steps (.const 2) (fun _ => by omega) fun _ => by omega

/-- P03 Fact A.3, the circuit: with `T = 2^l`, it has `2 T - 1` copies of `𝒜` and of its inverse, at most as many tests,
and `O(T)` other steps. Templates carry out the Fourier transforms `F`, which may have further gates. -/
theorem calls_circuit [∀ j, Zero (M j)] (h : HStg Q True a o N c (fun _ => 1) (.when ⊤) (.when ⊤) A (.exact 0))
    (pos : ∀ i, 1 ≤ c i) (hB : Q.Reg B) (hN : PBd Q.par N) (hl : PolyU Q.par l) (h₀ : Poly Q.all r₀)
    (hg : Poly (Q.on B) fun p => g p.1 p.2.1) (hM : Q.Reg M) (blank : Poly Q.all fun j => (0 : M j)) [Extra]
    [Extra.Hosted] {F : ∀ j, Staged (Ctl (l (Q.π j)) × M j) (Ctl (l (Q.π j)) × M j)} (fourier : QStg Q True ⊤ ⊤ F) :
    HCalls Q a o (fun i => 2 ^ l i) (fun i => (2 * 2 ^ l i - 1) * c i) (fun _ => 1) ⊤
      (fun 𝓑 j => circuit (A 𝓑 j) (r₀ j) 𝓑.blank (g j) (F j)) (.exact 1) := by
  have hQ := h.ok
  have hT := (Poly.const 2).nat_pow (hQ.poly hl)
  let C j := Ctl (l (Q.π j)) × M j
  have hC : Q.Reg C := by staged [C]
  have reg : Q.Occ (fun j => C j × B j) ⊤ := .of_small (hC.prod hB)
  have zero : Poly Q.all fun j => ((0, 0) : C j) := .mk (.lam .const hT.zmod_zero.weaken) blank
  have start : QStg Q False ⊤ ⊤ fun j => map fun _ : Unit => (((0, 0) : C j), r₀ j) :=
    .injection (fun _ _ => ()) (fun _ _ => rfl) (zero.mk h₀).weaken
  have round :=
    (stg_iteration (Q := Q.round l) (g := fun p => g p.1) (M := fun p => M p.1) (b := fun p => p.2.1.n)
      h.weakenPar (fun p => pos p.1) hB.extPar hM.extPar hl.weaken h₀.weaken
    (hg.feed (f := g) Ctx.Le.refl.ext⁺ .var fun _ => trivial) .var).pow
    (((PBd.const 2).mul (hN.weaken.add (.const 1))).add (.const 9)) (n := fun p => 2 ^ p.2.1.n)
    ((Poly.const 2).nat_pow .var)
  let V (𝓑 : Plug) j b := iter (S := fun _ => _)
    (fun _ => iteration (N := M j) (l := l (Q.π j)) (A 𝓑 j) (aboutBad (g j) b) (aboutZero (r₀ j) 𝓑.blank b)) (2 ^ b)
  have rounds := HStg.chain (r := fun _ => 1) (S := fun _ j _ => C j × B j)
    (σ := fun 𝓑 j _ => Codes.when (A := fun j => C j × B j) ⊤ 𝓑 j)
    (E := fun 𝓑 j => iter (S := fun _ => _) (V 𝓑 j)) (V := V)
    (M := fun i k => 2 ^ k * (2 * (N i + 1) + 9)) (d := fun i k => 2 ^ k * (2 * c i)) hl (fun _ _ _ => rfl)
    (.relabel hQ reg.when reg.when (.const _) (fun _ _ => .refl _) (fun _ _ _ => rfl) _) round
    fun _ _ _ => Tally.add_sum_mem
  have geom (x l : ℕ) : ∑ b ∈ Finset.range l, 2 ^ b * x + x = 2 ^ l * x := by
    induction l with
    | zero => simp
    | succ l ih => rw [Finset.sum_range_succ, pow_succ, mul_right_comm]; omega
  have first := (idle h.oneWay hC).recount (c' := c) (tight' := .exact 1)
    fun i u ⟨calls, (tests : u.2.1 ≤ 0 * c i)⟩ le => ⟨le, calls, show u.2.1 ≤ 1 * c i by omega⟩
  have forth := HStg.small (a := a) (o := o) (r := fun _ => 1) (start.seq (fourier.oneWay.before_all hB))
    (tight := .exact 1)
  have back := HStg.small (rev := False) (a := a) (o := o) (r := fun _ => 1) (fourier.adj.before_all hB)
    (tight := .exact 1)
  refine (HCalls.born (forth.seq (first.seq (rounds.seq back))) reg (fun _ _ => id)
    (fun _ _ _ _ _ => trivial) (Poly.app (δ := fun _ _ => ZMod _) Poly.var.fst.fst (.const 0)) (.of_small (.zmod hT))
    fun _ _ _ => trivial).steps
    (m := fun i => 3 * N i + 16 + l i) ((((PBd.const 3).mul hN).add (.const 16)).add hl.bd) (fun i => ?_) fun i => ?_
  · have steps := geom (2 * (N i + 1) + 9) (l i)
    have one_le : 1 ≤ 2 ^ l i := Nat.one_le_two_pow
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    nlinarith [Nat.zero_le (l i), Nat.zero_le (N i)]
  · have calls := geom (2 * c i) (l i)
    rw [Nat.sub_mul, mul_comm 2 (2 ^ l i), mul_assoc]
    omega

end AE

end QL
