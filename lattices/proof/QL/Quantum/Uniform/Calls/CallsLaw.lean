/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Stages.Trial
import QL.Quantum.Uniform.Holes.Fresh
public import QLStatement.Base.Tie.Circuit.Socket
public import QL.Quantum.Uniform.Holes.Op
import QL.Quantum.Stages.Rules.Forms

/-! # The operators of circuits with calls, and the distribution of their outputs -/

public section

namespace QL

open Crypto Matrix Staged Quantum Ket Function
open scoped Kronecker

namespace Staged

variable {A B K H W : Type} {r r' : ℕ}

@[simp] theorem mat_beside [DecidableEq H] (C : Staged A B) : (beside C : Staged (A × H) _).mat = C.mat ⊗ₖ 1 := by
  ext p q
  simp [beside, Matrix.one_apply, Ket.ctl]

@[simp] theorem mat_under [DecidableEq K] {A B : K → Type} (C : ∀ k, Staged (A k × H) (B k × H)) :
    (under C).mat = Hole.sigma fun k => (C k).mat := by
  rw [under, mat_map_seq]
  refine (congrArg (submatrix · id _) (mat_seq_equiv _ (Equiv.sigmaProdDistrib ..).symm)).trans ?_
  rw [mat_ctl]
  rfl

@[simp] theorem mat_guided [DecidableEq K] (C : K → Staged (A × H) (B × H)) :
    (guided C).mat = Hole.ctl fun k => (C k).mat := by
  rw [guided, mat_map_seq]
  refine (congrArg (submatrix · id _)
    (mat_seq_equiv _ ((Equiv.sigmaEquivProd ..).trans (Equiv.prodAssoc ..).symm))).trans ?_
  ext p q
  simp [Hole.ctl, Ket.ctl, blockDiagonal'_apply]

/-- The registers `e k` and the others. -/
@[expose] noncomputable def splitRegs (e : Fin r ↪ Fin r') :
    A × (Fin r' → W) ≃ (A × (Fin r → W)) × ({k // k ∉ Set.range e} → W) where
  toFun p := ((p.1, p.2 ∘ e), fun k => p.2 k)
  invFun p := (p.1.1, fun k => if h : k ∈ Set.range e then p.1.2 h.choose else p.2 ⟨k, h⟩)
  left_inv p := Prod.ext rfl (funext fun k => by
    dsimp only
    split
    exacts [congrArg p.2 (Exists.choose_spec ‹_›), rfl])
  right_inv p := Prod.ext (Prod.ext rfl (funext fun k => (dite_eq_left ⟨k, rfl⟩).trans
    (congrArg _ (e.injective (Exists.choose_spec (⟨k, rfl⟩ : e k ∈ Set.range e)))))) (funext fun k => dite_eq_right k.2)

@[simp] theorem mat_onRegs (e : Fin r ↪ Fin r') (C : Staged (A × (Fin r → W)) (B × (Fin r → W))) :
    (onRegs e C).mat = Hole.onRegs e C.mat := by
  classical
  rw [onRegs, mat_map_seq]
  refine (congrArg (submatrix · id _) (mat_seq_equiv _ (splitRegs e).symm)).trans ?_
  ext p q
  simp [splitRegs, Hole.onRegs, Matrix.one_apply, funext_iff, comp_def]

end Staged

@[simp] theorem Socket.mat_call {a o : ℕ} (𝓢 : Socket a o) (x) :
    (𝓢.call x).mat = Hole.atReg (0 : Fin 1) (𝓢.circuit x).mat := by
  rw [call, mat_map_seq]
  refine (congrArg (submatrix · id _) (mat_seq_equiv _ ((Equiv.refl _).prodCongr (Equiv.funUnique ..).symm))).trans ?_
  ext p q
  simp [Hole.atReg, Fin.eq_zero, Prod.map]

namespace Caller

private theorem hasLaw_congr {T Y : Type} {C C' : Staged Unit T} {out : T → Y} {μ : PMF Y} {c c'}
    (h : Trial.HasLaw ⟨T, C, out, c⟩ μ) (e : ∀ t, ‖C'.mat t ()‖ ^ 2 = ‖C.mat t ()‖ ^ 2) :
    Trial.HasLaw ⟨T, C', out, c'⟩ μ := fun y =>
  (h y).trans (tsum_congr fun t => by simp only [Trial.amp, e])

variable {W Y Z T : Type} [Fintype W] {r r' : ℕ} {φ : W → ℂ}

/-- The state after `C`, when each register starts in the state `φ`. -/
@[expose]
noncomputable def after (C : Staged (Unit × (Fin r → W)) (T × (Fin r → W))) (φ : W → ℂ) : T × (Fin r → W) → ℂ :=
  C.mat *ᵥ fun q => tensorOfFamily (fun _ => φ) q.2

/-- A state with the same probabilities for the other qubits. -/
@[expose]
noncomputable def reduced (Ψ : T × (Fin r → W) → ℂ) : Staged Unit T := step (.of fun t _ => √(nsq fun h => Ψ (t, h)))

/-- What is seen of a state when the registers are discarded. -/
noncomputable abbrev seen (Ψ : T × (Fin r → W) → ℂ) (out : T → Y) : Trial Y := { T, circuit := reduced Ψ, out }

/-- The output has the distribution `μ`, when each register starts in the state `φ`. -/
@[expose] def HasLaw (R : Caller W r Y) (φ : W → ℂ) (μ : PMF Y) : Prop := (seen (after R.circuit φ) R.out).HasLaw μ

private theorem normSq_seen (Ψ : T × (Fin r → W) → ℂ) (t) : ‖(reduced Ψ).mat t ()‖ ^ 2 = nsq fun h => Ψ (t, h) := by
  simp [reduced, Real.sq_sqrt (nsq_nonneg _)]

/-- The registers in `F` are fresh, whatever the other qubits hold. -/
private def Fresh (φ : W → ℂ) (F : Finset (Fin r)) (Ψ : T × (Fin r → W) → ℂ) : Prop :=
  ∀ t, Hole.Fresh φ F fun g => Ψ (t, g)

section Further

variable {B : T → Type} {e : Fin r' ↪ Fin r} {C : Staged (Unit × (Fin r → W)) (T × (Fin r → W))}
  {D : ∀ t, Staged (Unit × (Fin r' → W)) (B t × (Fin r' → W))} {F F' : Finset (Fin r)}

private theorem after_further (t b h) :
    after (C ⨾ .map (fun p => (⟨p.1, ()⟩, p.2)) ⨾ under fun t => onRegs e (D t)) φ (⟨t, b⟩, h) =
      (Hole.onRegs e (D t).mat *ᵥ fun p => after C φ (t, p.2)) (b, h) := by
  classical
  have row q : (C ⨾ .map (fun p => (⟨p.1, ()⟩, p.2)) ⨾ under fun t => onRegs e (D t)).mat (⟨t, b⟩, h) q =
      ∑ g, Hole.onRegs e (D t).mat (b, h) ((), g) * C.mat (t, g) q := by
    refine (finsum_eq_sum_of_support_subset (s := Finset.univ.map ⟨(t, ·), Prod.mk_right_injective t⟩) _ ?_).trans ?_
    · rintro ⟨s, g⟩ ne
      obtain rfl : t = s := by_contra fun off => left_ne_zero_of_mul ne (by
        simp [mat_map_seq, Hole.sigma, blockDiagonal'_apply_ne _ _ _ off])
      simp
    · simp [mat_map_seq, Hole.sigma]
  simp only [after, mulVec, dotProduct, row, Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type,
    Fintype.sum_unique, mul_assoc]
  exact Finset.sum_comm

private theorem Fresh.further (h : Fresh φ F (after C φ)) (hF' : F' ⊆ F) (d : ∀ k, e k ∉ F') :
    Fresh φ F' (after (C ⨾ .map (fun p => (⟨p.1, ()⟩, p.2)) ⨾ under fun t => onRegs e (D t)) φ) := by
  rintro ⟨t, b⟩
  simp only [after_further]
  exact .onRegs (fun _ => (h t).mono hF') e.injective d ..

private theorem Fresh.hasLaw_further (h : Fresh φ F (after C φ)) (hF : ∀ k, e k ∈ F) (one : nsq φ = 1) {out : T → Y}
    {μ : PMF Y} (law : (seen (after C φ) out).HasLaw μ) {L : Y → Caller W r' Z} {ν : Y → PMF Z}
    (hL : ∀ y ∈ μ.support, (L y).HasLaw φ (ν y)) :
    (seen (after (C ⨾ .map (fun p => (⟨p.1, ()⟩, p.2)) ⨾ under fun t => onRegs e (L (out t)).circuit) φ)
      fun x => (L _).out x.2).HasLaw (μ.bind ν) := by
  refine hasLaw_congr (law.bind (L := fun y => seen (after (L y).circuit φ) (L y).out)
    fun y hy => hL y (law.mem_support.2 hy)) fun ⟨t, b⟩ => ?_
  refine (normSq_seen ..).trans (.trans ?_ (congrArg (‖·‖ ^ 2) (Trial.amp_bind (R := seen (after C φ) out)
    (L := fun y => seen (after (L y).circuit φ) (L y).out) ⟨t, b⟩)).symm)
  simp only [after_further, (h t).nsq_onRegs e.injective hF one, norm_mul, mul_pow, Trial.amp, normSq_seen]
  rfl

end Further

private theorem fresh_onRegs {e : Fin r' ↪ Fin r} {C : Staged (Unit × (Fin r' → W)) (T × (Fin r' → W))}
    {F : Finset (Fin r)} (d : ∀ k, e k ∉ F) : Fresh φ F (after (onRegs e C) φ) := fun t => by
  rw [after, mat_onRegs]
  exact .onRegs (fun _ => Hole.fresh_tensor) e.injective d ..

namespace HasLaw

variable {R : Caller W r Y} {μ : PMF Y}

theorem onRegs (h : R.HasLaw φ μ) (one : nsq φ = 1) (e : Fin r ↪ Fin r') :
    (seen (after (onRegs e R.circuit) φ) R.out).HasLaw μ := by
  refine hasLaw_congr h fun t => ?_
  have idle : nsq (tensorOfFamily fun _ : Fin r' => φ) = 1 := (nsq_tensorOfFamily _).trans (by simp [one])
  rw [normSq_seen, normSq_seen]
  simp only [after, mat_onRegs, Hole.fresh_tensor.nsq_onRegs e.injective (fun _ => Finset.mem_univ _) one, idle,
    one_mul]

theorem unique {μ'} (h : R.HasLaw φ μ) (h' : R.HasLaw φ μ') : μ = μ' := Trial.HasLaw.unique h h'

open Classical in
/-- The state of the text lies in a state `ψ` of the hardware. -/
theorem of_sum {Λ : Type} [Fintype Λ] [Nonempty Λ] {ψ : Λ → ℂ} (one : nsq ψ = 1) {F : Finset (R.T × (Fin r → W))}
    {z : R.T × (Fin r → W) → Λ} (state : ψ = ∑ q ∈ F, after R.circuit φ q • Pi.single (z q) 1) (inj : Set.InjOn z F)
    (off : ∀ q ∉ F, after R.circuit φ q = 0) {out : Λ → Y} (read : ∀ q ∈ F, out (z q) = R.out q.1) :
    R.HasLaw φ ((Ket.born ψ).map out) := Trial.HasLaw.of_tsum fun f => by
  have prob v : Ket.born ψ v = .ofReal (‖ψ v‖ ^ 2) :=
    (PMF.ofReal_real _ v).symm.trans (congrArg _ (born_real one v))
  calc ∑' y, (Ket.born ψ).map out y * f y = ∑' v, Ket.born ψ v * f (out v) := PMF.tsum_map_mul ..
    _ = ∑' q : R.T × (Fin r → W), .ofReal (‖after R.circuit φ q‖ ^ 2) * f (R.out q.1) := by
      simp only [prob]
      rw [state]
      exact Amp.tsum_sum_ket inj (fun q => Not.imp_symm (off q)) fun q hq => congrArg f (read q hq)
    _ = _ := by
      rw [ENNReal.tsum_prod']
      refine tsum_congr fun t => ?_
      rw [Trial.amp, normSq_seen, nsq, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, tsum_fintype,
        Finset.sum_mul]

/-- Born's rule. -/
theorem read [Fintype T] [Nonempty T] [Nonempty W] {C : Staged (Unit × (Fin r → W)) (T × (Fin r → W))}
    (one : nsq (after C φ) = 1) (out : T → Y) :
    HasLaw ⟨T, C, out⟩ φ ((Ket.born (after C φ)).map fun p => out p.1) := by
  have whole : nsq ((reduced (after C φ)).mat · ()) = 1 := by
    simpa only [nsq, normSq_seen, Fintype.sum_prod_type] using one
  have same : Ket.born ((reduced (after C φ)).mat · ()) = (Ket.born (after C φ)).map Prod.fst :=
    PMF.ext_real fun t => (born_real whole t).trans ((normSq_seen ..).trans (real_map_born_fst one injective_id t).symm)
  exact PMF.map_comp Prod.fst _ out ▸ same ▸ Trial.HasLaw.born whole out

theorem born [Fintype T] [Nonempty T] [Nonempty W] {C : Staged (Unit × (Fin r → W)) (T × (Fin r → W))}
    (one : nsq (after C φ) = 1) (out : T → Y) :
    (born C out).HasLaw φ ((Ket.born (after C φ)).map fun p => out p.1) := read one out

theorem of {R : Trial Y} (h : R.HasLaw μ) : (of R : Caller W 0 Y).HasLaw φ μ := by
  classical
  refine hasLaw_congr h fun t => (normSq_seen ..).trans ?_
  simp [nsq, after, Caller.of, mulVec, dotProduct, tensorOfFamily_apply, Fintype.sum_prod_type]

theorem map (h : R.HasLaw φ μ) (f : Y → Z) : (R.map f).HasLaw φ (μ.map f) := Trial.HasLaw.map h f

theorem shown (h : R.HasLaw φ μ) (v : Y → BinaryTree) : (R.shown v).HasLaw φ μ := by
  unfold HasLaw after Caller.shown
  rw [mat_seq_holds]
  exact h

theorem bind (h : R.HasLaw φ μ) (one : nsq φ = 1) {L : Y → Caller W r' Z} {ν : Y → PMF Z}
    (hL : ∀ y ∈ μ.support, (L y).HasLaw φ (ν y)) : (R.bind L).HasLaw φ (μ.bind ν) :=
  (fresh_onRegs (F := Finset.univ.filter (r ≤ ·.1)) (by simp)).hasLaw_further (by simp) one (h.onRegs one _) hL

theorem iter {S : ℕ → Type} {R : Caller W r (S 0)} {L : ∀ l, S l → Caller W r' (S (l + 1))} {n : ℕ}
    {μ : ∀ l ≤ n, PMF (S l)} {ν : ∀ l < n, S l → PMF (S (l + 1))} (h : R.HasLaw φ (μ 0 n.zero_le)) (one : nsq φ = 1)
    (hL : ∀ l (hl : l < n), ∀ s ∈ (μ l hl.le).support, (L l s).HasLaw φ (ν l hl s))
    (hμ : ∀ l (hl : l < n), μ (l + 1) hl = (μ l hl.le).bind (ν l hl)) : (R.iter L n).HasLaw φ (μ n le_rfl) := by
  suffices ∀ l (hl : l ≤ n), Fresh φ (Finset.univ.filter (r + l * r' ≤ ·.1)) (after (R.rounds L n l) φ) ∧
      (seen (after (R.rounds L n l) φ) (R.states L l).2).HasLaw (μ l hl) from (this n le_rfl).2
  intro l hl
  induction l with
  | zero => exact ⟨fresh_onRegs (by simp), h.onRegs one _⟩
  | succ l ih =>
    obtain ⟨fresh, law⟩ := ih (by omega)
    rw [rounds, dite_eq_left (show l < n from hl), hμ l hl]
    exact ⟨fresh.further (fun k => by simp [Nat.succ_mul]; omega)
      (fun k => by simp [mul_comm _ r', Nat.mul_succ, add_comm]),
      fresh.hasLaw_further (by simp [mul_comm]) one law (hL l hl)⟩

end HasLaw

end Caller

end QL
