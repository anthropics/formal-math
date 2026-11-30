/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Universal.Jobs
import QL.Quantum.Stages.Trial
import QL.Quantum.Uniform.Holes.Fresh
import QL.Comb.Fun
import QL.Quantum.Stages.Rules.Forms

/-! # The universal circuit has the law of its jobs, one after the other (P03 Lemma 18.8, first step) -/

public section

namespace QL

open Crypto Quantum Matrix Ket Function Staged
open scoped ENNReal Kronecker

private theorem sum_enorm {A : Type} [Fintype A] (ψ : A → ℂ) : ∑ x, ‖ψ x‖ₑ ^ 2 = .ofReal (nsq ψ) := by
  rw [nsq, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  simp [ENNReal.ofReal_pow]

private theorem sum_enorm_eq_one {A : Type} [Fintype A] {ψ : A → ℂ} (h : nsq ψ = 1) : ∑ x, ‖ψ x‖ₑ ^ 2 = 1 := by
  rw [sum_enorm, h, ENNReal.ofReal_one]

private theorem sum_ket {A : Type} [Fintype A] [DecidableEq A] (z : A) : ∑ x, ‖ket z x‖ₑ ^ 2 = 1 :=
  sum_enorm_eq_one (nsq_ket z)

/-! ## Deferred measurement on a work block

Each step acts on a register, `B` hidden registers and one fresh hidden register; it leaves a further register and the
fresh register behind, which are not used again. -/

/-- The part of the state after a step in which what is left behind holds `e`. -/
private noncomputable def Hole.kraus {a o B : ℕ} (β : HBox a o) {S S' E : Type} [Fintype S]
    (T : Matrix ((E × S') × β.Regs (B + 1)) (S × β.Regs (B + 1)) ℂ) (e : E × β.W)
    (ψ : S × β.Regs B → ℂ) : S' × β.Regs B → ℂ :=
  fun p => (T *ᵥ fun q => ψ (q.1, Fin.init q.2) * β.adv (q.2 (Fin.last _))) ((e.1, p.1), Fin.snoc p.2 e.2)

namespace Hole

/-- The work block and the fresh register of the step `l`. -/
private def slot (B : ℕ) {n l : ℕ} (hl : l < n) (k : Fin (B + 1)) : Fin (B + n) :=
  ⟨if k.1 < B then k.1 else B + l, by split <;> omega⟩

private theorem slot_injective {B n l : ℕ} (hl : l < n) : (slot B hl).Injective := fun k k' e => by
  have e : (if k.1 < B then k.1 else B + l) = if k'.1 < B then k'.1 else B + l := congrArg Fin.val e
  have := k.2; have := k'.2
  ext; split_ifs at e <;> omega

variable {a o B n : ℕ} {β : HBox a o}

/-- A step on the work block and the fresh register `k`; the sums run over the contents `g` of the other registers. -/
private theorem sum_step_le {S S' E : Type} [Fintype S] [Fintype E] {k : Fin n} {Ψ : S × β.Regs (B + n) → ℂ}
    (fresh : ∀ x, Fresh β.adv {k.natAdd B} fun g => Ψ (x, g))
    {T : Matrix ((E × S') × β.Regs (B + 1)) (S × β.Regs (B + 1)) ℂ} {F : (S × β.Regs B → ℂ) → ℝ≥0∞}
    {F' : (S' × β.Regs B → ℂ) → ℝ≥0∞} (smul : ∀ (c : ℂ) ψ, F (c • ψ) = ‖c‖ₑ ^ 2 * F ψ)
    (hF : ∀ ψ, ∑ e, F' (kraus β T e ψ) ≤ F ψ) :
    ∑ e, ∑ g : Fin n → β.W, F' (fun p => (onRegs (slot B k.2) T *ᵥ Ψ) ((e, p.1), Fin.append p.2 g)) ≤
      ∑ g : Fin n → β.W, F fun p => Ψ (p.1, Fin.append p.2 g) := by
  choose χ inv eq using fresh
  simp only [Finset.prod_singleton, Finset.mem_singleton] at inv eq
  let φ (g : Fin n → β.W) (p : S × β.Regs B) := χ p.1 (Fin.append p.2 g)
  have block (i : Fin B) : slot B k.2 i.castSucc = i.castAdd n := Fin.ext (by simp [slot])
  have last : slot B k.2 (.last B) = k.natAdd B := Fin.ext (by simp [slot])
  have before g : (fun p : S × β.Regs B => Ψ (p.1, Fin.append p.2 g)) = β.adv (g k) • φ g :=
    funext fun p => by simp [eq, φ, mul_comm]
  have after e g : (fun p : S' × β.Regs B => (onRegs (slot B k.2) T *ᵥ Ψ) ((e, p.1), Fin.append p.2 g)) =
      kraus β T (e, g k) (φ g) := funext fun p => by
    rw [onRegs_mulVec (slot_injective _), kraus]
    refine congrArg₂ (fun v h => (T *ᵥ v) (_, h)) (funext fun q => ?_) (funext fun i => ?_)
    · rw [eq, ← last, (slot_injective _).extend_apply]
      refine congrArg (· * _) (inv _ _ _ fun j ne => ?_)
      induction j using Fin.addCases with
      | left j => rw [Fin.append_left, ← block, (slot_injective _).extend_apply]; rfl
      | right j =>
        refine (Function.extend_apply' _ _ _ fun ⟨i, e⟩ => ?_).trans (by simp)
        induction i using Fin.lastCases
        exacts [ne (e ▸ last), Fin.castAdd_ne_natAdd _ _ (block _ ▸ e)]
    · induction i using Fin.lastCases <;> simp [block, last]
  have kept g w : φ (Function.update g k w) = φ g := funext fun p => inv _ _ _ fun j ne => by
    induction j using Fin.addCases with
    | left j => simp
    | right j => simpa using Function.update_of_ne (fun e => ne (congrArg _ e)) ..
  have swap : Function.Involutive fun p : β.W × (Fin n → β.W) => (p.2 k, Function.update p.2 k p.1) := fun p => by simp
  simp only [after, before, smul]
  rw [Finset.sum_comm, ← one_mul (∑ g, _), ← sum_enorm_eq_one β.nsq_adv, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
    ← swap.bijective.sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun g _ => ?_
  simp only [Function.update_self, kept, ← Finset.mul_sum]
  exact mul_le_mul_right ((Fintype.sum_prod_type_right' _).symm.trans_le (hF _)) _

variable {C C' J X O : Type}

/-- `Universal.Plan.turn` with the parts of the plan that it reads as arguments. -/
@[expose] def turn (z : X) (r : C → Bool) (n : C → X → C') : C × J × X × O → (C × J × X × O) × C' × X
  | (c, spare, x, more) =>
    let read := bif r c then x else z
    ((c, spare, read, more), n c read, bif r c then z else x)

/-- What `turn` was applied to. -/
@[expose] def unturn (r : C → Bool) : (C × J × X × O) × C' × X → C × J × X × O
  | ((c, spare, read, more), _, x) => (c, spare, bif r c then read else x, more)

theorem unturn_turn (z : X) (r : C → Bool) (n : C → X → C') (p : C × J × X × O) :
    unturn r (turn z r n p) = p := by
  cases h : r p.1 <;> simp [turn, unturn, h]

end Hole

namespace Universal

variable {a o n : ℕ} {Y : Type}

/-! ## All rounds -/

/-- The block in the state `φ`, the further qubits and the further register in the state `χ`. -/
private def alongside {W : Type} (χ : (Fin o → Bool) × W → ℂ) (φ : (Fin n → Bool) × (Fin n → W) → ℂ) :
    ((Fin n → Bool) × (Fin o → Bool)) × (Fin (n + 1) → W) → ℂ :=
  fun q => χ (q.1.2, q.2 (Fin.last _)) * φ (q.1.1, Fin.init q.2)

/-- The part of the state in which `x` is left behind: the content of the qubits if they are read, else zeros. -/
private noncomputable def leave {H : Type} (r : Bool) (x : Fin n → Bool) (φ : (Fin n → Bool) × H → ℂ) :
    (Fin n → Bool) × H → ℂ :=
  bif r then tensorOfTwo (ket fun _ => false) fun h => φ (x, h) else ket (fun _ => false) x • φ

section
open Hole

private theorem mat_held {A K : Type} [Enc K] [DecidableEq A] (v : A → K) :
    (writes (fun a => (v a, a)) (·.1) ⨾ (map fun a => (v a, a)).adj).mat = 1 := by
  classical
  ext q p
  by_cases same : q = p <;> simp [mat_seq_adj_map, funMatrix_apply, one_apply, same]

private theorem mat_one_seq {A B : Type} [DecidableEq A] {D : Staged A A} (one : D.mat = 1) (E : Staged A B) :
    (D ⨾ E).mat = E.mat := by
  ext b a
  refine (finsum_eq_single _ a fun a' ne => ?_).trans ?_ <;> simp [*]

private theorem mat_beside_map_seq {A B H K : Type} (f : A → B) (E : Staged (B × H) K) :
    (beside (map f) ⨾ E).mat = E.mat.submatrix id (Prod.map f id) := by
  classical
  ext k p
  refine (finsum_eq_single _ (f p.1, p.2) fun y ne => ?_).trans (by simp [funMatrix_apply, Prod.map])
  simp only [mat_beside, mat_map, kroneckerMap_apply, funMatrix_apply, one_apply, ite_zero_mul_ite_zero]
  exact mul_eq_zero_of_right _ (ite_eq_right fun e => ne (Prod.ext e.1 e.2))

private theorem mat_seq_beside_map {A B B' H : Type} [DecidableEq B'] (D : Staged A (B × H)) {f : B → B'} {g : B' → B}
    (inv : LeftInverse g f) {E : Staged B B'} (classical_step : E.mat = (map f).mat) (p q) :
    (D ⨾ beside E).mat p q = if f (g p.1) = p.1 then D.mat (g p.1, p.2) q else 0 := by
  classical
  refine (finsum_eq_single _ (g p.1, p.2) fun y ne => mul_eq_zero_of_left ?_ _).trans
    (by simp [classical_step, funMatrix_apply, eq_comm])
  simp only [mat_beside, classical_step, mat_map, kroneckerMap_apply, funMatrix_apply, one_apply, ite_zero_mul_ite_zero]
  exact ite_eq_right fun e => ne (Prod.ext (by rw [e.1, inv]) e.2.symm)

variable {β : HBox a o} {C U} {m : ℕ} (P : Plan (sock β C U) Y n m) (σ : ℕ → Option Copy)

/-- Between the exchanges the fixed register stands for the fresh register of the round. -/
private theorem mat_exchanged {A A' : Type} {l : ℕ} (hl : l < m)
    (D : Staged (A × (Fin (n + 1) → β.W)) (A' × (Fin (n + 1) → β.W))) :
    (Plan.exchange (.natAdd n ⟨l, hl⟩) ⨾ onRegs (Plan.fixed n m) D ⨾ Plan.exchange (.natAdd n ⟨l, hl⟩)).mat =
      Hole.onRegs (slot n (hl.trans m.lt_succ_self)) D.mat := by
  classical
  let π := Equiv.swap (Fin.natAdd n ⟨l, hl⟩).castSucc (Fin.last (n + m))
  have place (k) : π (Plan.fixed n m k) = slot n (hl.trans m.lt_succ_self) k := by
    have val : (Plan.fixed n m k).1 = if k.1 < n then k.1 else n + m := rfl
    by_cases hk : k.1 < n
    · refine (Equiv.swap_apply_of_ne_of_ne ?_ ?_).trans (Fin.ext ?_) <;> simp [val, slot, Fin.ext_iff, hk] <;> omega
    · exact (congrArg π (Fin.ext (by simp [val, hk]))).trans
        ((Equiv.swap_apply_right ..).trans (Fin.ext (by simp [slot, hk])))
  have twice (h : Fin (n + m + 1) → β.W) : (h ∘ π) ∘ π = h := funext fun k => congrArg h (Equiv.swap_apply_self ..)
  ext p q
  have last : (onRegs (Plan.fixed n m) D ⨾ Plan.exchange (.natAdd n ⟨l, hl⟩)).mat p (q.1, q.2 ∘ π) =
      (onRegs (Plan.fixed n m) D).mat (p.1, p.2 ∘ π) (q.1, q.2 ∘ π) := by
    refine (finsum_eq_single _ (p.1, p.2 ∘ π) fun y ne => mul_eq_zero_of_left ?_ _).trans
      ((congrArg (· * _) ?_).trans (one_mul _))
    · exact ite_eq_right fun e => ne (by rw [e]; exact Prod.ext rfl (twice _).symm)
    · exact ite_eq_left (by exact Prod.ext rfl (twice _).symm)
  rw [Plan.exchange, mat_map_seq, submatrix_apply]
  refine last.trans ?_
  have off (k) : π k ∉ Set.range (slot n (hl.trans m.lt_succ_self)) ↔ k ∉ Set.range (Plan.fixed n m) := by
    simp only [← funext place, Set.mem_range, π.apply_eq_iff_eq]
  simp only [mat_onRegs, Hole.onRegs, of_apply, comp_assoc, show π ∘ Plan.fixed n m = _ from funext place]
  congr 1
  exact propext (π.forall_congr fun k => by rw [off]; rfl)

open Classical in
private theorem mat_round (l p q) : (P.round σ l).mat p q =
    if P.turn l (unturn (P.read l) p.1) = p.1 ∧ p.1.1.1 = q.1.1 then (P.core σ l q.1.1).mat
      ((unturn (P.read l) p.1).2, p.2) ((q.1.2, fun _ => false), q.2) else 0 := by
  have swept : (map (P.turn l) ⨾ cleanBut (·.2.2) fun p => (p.1, p.2.1)).mat = (map (P.turn l)).mat :=
    mat_seq_holds (map (P.turn l)) fun _ => .nil
  rw [Plan.round, mat_one_seq (by rw [mat_beside, mat_held, one_kronecker_one]), mat_beside_map_seq, submatrix_apply,
    mat_seq_beside_map _ (f := P.turn l) (g := unturn (P.read l)) (unturn_turn _ _ (P.move l))
      swept, mat_guided, ite_and]
  congr 1
  obtain ⟨⟨⟨c, _⟩, _⟩, _⟩ := p
  by_cases same : c = q.1.1 <;> simp [Hole.ctl, Ket.ctl, unturn, Prod.map, same]

/-- The part of the round `l` that leaves `e` behind and leads to the configuration `c`. -/
private noncomputable def part (l : ℕ) (e : P.Left l) (c : P.C (l + 1)) :
    Matrix ((Unit × (Fin n → Bool)) × β.Regs (n + 1)) ((Fin n → Bool) × β.Regs (n + 1)) ℂ :=
  (P.round σ l).mat.submatrix (fun p => ((e, c, p.1.2), p.2)) fun q => ((e.1, q.1), q.2)

private theorem after_round {l} (hl : l < m) (z e c x h) :
    Caller.after (P.rounds σ (l + 1)) β.adv (((z, e), c, x), h) =
      (Hole.onRegs (slot n (hl.trans m.lt_succ_self)) (part P σ l e c) *ᵥ
        fun q => Caller.after (P.rounds σ l) β.adv ((z, e.1, q.1), q.2)) (((), x), h) := by
  classical
  have row q : (P.rounds σ (l + 1)).mat (((z, e), c, x), h) q =
      ∑ y : (Fin n → Bool) × β.Regs (n + m + 1), Hole.onRegs (slot n (hl.trans m.lt_succ_self)) (part P σ l e c)
        (((), x), h) y * (P.rounds σ l).mat ((z, e.1, y.1), y.2) q := by
    rw [Plan.rounds, dite_eq_left hl]
    refine (finsum_congr fun b => congrArg (· * _)
      (mat_seq_beside_map _ (Equiv.prodAssoc ..).right_inv rfl (((z, e), c, x), h) b)).trans ?_
    simp only [mat_guided, mat_exchanged]
    let place : (Fin n → Bool) × β.Regs (n + m + 1) ↪ (Junk P.Left l × P.C l × (Fin n → Bool)) × β.Regs (n + m + 1) :=
      ⟨fun y => ((z, e.1, y.1), y.2), fun _ _ e => by simpa [Prod.ext_iff] using e⟩
    refine (finsum_eq_sum_of_support_subset (s := Finset.univ.map place) _ ?_).trans ?_
    · rintro ⟨⟨z', c', x'⟩, g⟩ ne
      replace ne := left_ne_zero_of_mul ne
      obtain rfl : z = z' := by_contra fun off => ne (by simp [Hole.ctl, Ket.ctl, off])
      obtain rfl : e.1 = c' := by_contra fun off => ne (by simp [Hole.ctl, Ket.ctl, Hole.onRegs, mat_round, off])
      simpa using ⟨x', g, rfl⟩
    · rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun y _ => congrArg (· * _) (ite_eq_left rfl |>.trans (ite_eq_left rfl))
  simp only [Caller.after, mulVec, dotProduct, row, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- The state after `l` rounds. -/
private noncomputable def state (l : ℕ) : (Junk P.Left l × P.C l × (Fin n → Bool)) × β.Regs (n + (m + 1)) → ℂ :=
  Caller.after (P.rounds σ l) β.adv

private theorem state_zero (p) :
    state P σ 0 p = ket (fun _ => false) p.1.2.2 * Amp.ket P.start p.1.2.1 * tensorOfFamily (fun _ => β.adv) p.2 := by
  classical
  simp [state, Caller.after, Plan.rounds, mulVec, dotProduct, Fintype.sum_prod_type, funMatrix_apply, one_apply,
    Pi.single_apply, Amp.ket_apply, Prod.ext_iff, show p.1.1 = () ↔ True from iff_true_intro rfl, ite_and]

/-- The registers of the later rounds are fresh. -/
private theorem fresh_state (k : Fin (m + 1)) {l} (hl : l ≤ m) (hk : l ≤ k) (t) :
    Fresh β.adv {k.natAdd n} fun g => state P σ l (t, g) := by
  induction l with
  | zero => exact .mono (F := .univ) ⟨fun _ => ket (fun _ => false) t.2.2 * Amp.ket P.start t.2.1, fun _ _ _ => rfl,
      fun g => state_zero P σ (t, g)⟩ (Finset.subset_univ _)
  | succ l ih =>
    obtain ⟨⟨z, e⟩, c, x⟩ := t
    simp only [state, after_round P σ hl]
    refine .onRegs (fun x => ih (by omega) (by omega) (z, e.1, x)) (slot_injective _) (fun i => ?_) ..
    simp only [slot, Finset.mem_singleton, Fin.ext_iff, Fin.val_natAdd]
    split <;> omega

variable {P σ} {f : Y → ℝ≥0∞} {F : ∀ l, P.C l → ((Fin n → Bool) × β.Regs n → ℂ) → ℝ≥0∞}

private theorem kraus_part {l c} {κ : P.J → ℂ} {A : (Wide (sock β C U) n → ℂ) → Wide (sock β C U) n → ℂ}
    (core : ∀ Φ p, ((P.core σ l c).mat *ᵥ Φ) p = κ p.1.1 * A Φ (p.1.2, p.2)) (j x y c' w ψ)
    [Decidable (P.move l c x = c')] :
    Hole.kraus β (part P σ l (c, j, x, y) c') ((), w) ψ = (if P.move l c x = c' then κ j else 0) • leave (P.read l c) x
      fun p => A (alongside (tensorOfTwo (ket fun _ => false) β.adv) ψ) ((p.1, y), Fin.snoc p.2 w) := by
  classical
  funext ⟨x', h⟩
  generalize e : (P.core σ l c).mat = M at core
  have prepared (p) : ∑ q : (Fin n → Bool) × β.Regs (n + 1), M p ((q.1, fun _ => false), q.2) *
      (ψ (q.1, Fin.init q.2) * β.adv (q.2 (Fin.last _))) =
        κ p.1.1 * A (alongside (tensorOfTwo (ket fun _ => false) β.adv) ψ) (p.1.2, p.2) := by
    rw [← core]
    simp [mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, alongside, tensorOfTwo_apply, mul_comm]
  simp only [Hole.kraus, part, mulVec, dotProduct, submatrix_apply, mat_round, e, and_true, ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, prepared, unturn]
  cases read : P.read l c <;> simp [Plan.turn, read, leave, tensorOfTwo_apply, Pi.single_apply, ite_and, eq_comm] <;>
    split_ifs <;> simp_all

variable (σ F) in
/-- The potential of the state after `l` rounds. -/
private noncomputable def potential (l : ℕ) : ℝ≥0∞ :=
  ∑' z, ∑' c, ∑ g : Fin (m + 1) → β.W, F l c fun p => state P σ l ((z, c, p.1), Fin.append p.2 g)

private theorem tsum_mul_le_potential (halt : ∀ c ψ, ∑ p, ‖ψ p‖ₑ ^ 2 * f (P.out c) ≤ F m c ψ) {μ}
    (law : (P.caller σ).HasLaw β.adv μ) : ∑' y, μ y * f y ≤ potential σ F m := by
  replace law : (Caller.born (P.rounds σ m) fun p => P.out p.2.1).HasLaw β.adv μ := by
    unfold Caller.HasLaw Caller.after Plan.caller Caller.map Caller.shown at law
    rwa [mat_seq_holds] at law
  refine (Trial.HasLaw.tsum_mul law f).trans_le (ENNReal.tsum_prod'.trans_le (ENNReal.tsum_le_tsum fun z =>
    ENNReal.tsum_prod'.trans_le (ENNReal.tsum_le_tsum fun c => ?_)))
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun g _ => halt c _)
  have weight x : ENNReal.ofReal (‖(Caller.reduced (state P σ m)).mat (z, c, x) ()‖ ^ 2) =
      ∑ h, ‖state P σ m ((z, c, x), h)‖ₑ ^ 2 := by simp [Caller.reduced, Real.sq_sqrt (nsq_nonneg _), sum_enorm]
  refine (tsum_fintype _).trans ((Finset.sum_congr rfl fun x _ => congrArg (· * f (P.out c)) (weight x)).trans ?_)
  simp only [← (Fin.appendEquiv n (m + 1)).sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

variable (smul : ∀ l c (κ : ℂ) ψ, F l c (κ • ψ) = ‖κ‖ₑ ^ 2 * F l c ψ)
include smul

private theorem potential_zero :
    potential σ F 0 = F 0 P.start (tensorOfTwo (ket fun _ => false) (tensorOfFamily fun _ => β.adv)) := by
  classical
  have split z c (g : Fin (m + 1) → β.W) : (fun p : _ × β.Regs n => state P σ 0 ((z, c, p.1), Fin.append p.2 g)) =
      (Amp.ket P.start c * tensorOfFamily (fun _ => β.adv) g) • tensorOfTwo (ket fun _ => false)
        (tensorOfFamily fun _ => β.adv) :=
    funext fun p => by simp [state_zero, tensorOfFamily_apply, tensorOfTwo_apply, Fin.prod_univ_add]; ring
  simp only [potential, split, smul]
  change ∑' _ : Unit, _ = _
  rw [tsum_fintype, Fintype.sum_unique, tsum_eq_single P.start fun c ne => by simp [Amp.ket_apply, ne]]
  simp [Amp.ket_apply, ← Finset.sum_mul, sum_enorm, β.nsq_adv]

private theorem potential_succ_le {l} (hl : l < m)
    (round : ∀ c ψ, ∑' e, ∑' c', ∑ w, F (l + 1) c' (Hole.kraus β (part P σ l (c, e) c') w ψ) ≤ F l c ψ) :
    potential σ F (l + 1) ≤ potential σ F l := by
  refine ENNReal.tsum_prod'.trans_le (ENNReal.tsum_le_tsum fun z => ENNReal.tsum_prod'.trans_le
    (ENNReal.tsum_le_tsum fun c => ?_))
  let K e c' ψ := ∑ w, F (l + 1) c' (Hole.kraus β (part P σ l (c, e) c') w ψ)
  have scales e c' (t : ℂ) ψ : K e c' (t • ψ) = ‖t‖ₑ ^ 2 * K e c' ψ := by
    simp only [K, Finset.mul_sum, ← smul]
    exact Finset.sum_congr rfl fun w _ => congrArg _ (funext fun p => by
      simp [Hole.kraus, mulVec, dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm])
  have step e c' := (Fintype.sum_unique _).symm.trans_le (sum_step_le (k := ⟨l, hl.trans m.lt_succ_self⟩)
    (Ψ := fun q => state P σ l ((z, c, q.1), q.2)) (fun x => fresh_state P σ _ hl.le le_rfl (z, c, x)) (scales e c')
    fun _ => le_rfl)
  refine le_trans (ENNReal.tsum_le_tsum fun e => ENNReal.tsum_le_tsum fun c' => le_of_eq_of_le ?_ (step e c'))
    (le_trans (le_of_eq ?_) (Finset.sum_le_sum fun g _ => round c _))
  · simp only [state, after_round P σ hl]
  · simp only [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, K]

/-- A potential `F` that no round increases bounds the expectation of `f` at the output. -/
private theorem le_of_potential {A : ∀ l, P.C l → (Wide (sock β C U) n → ℂ) → Wide (sock β C U) n → ℂ}
    (core : ∀ l < m, ∀ c, ∃ κ : P.J → ℂ, ∑' j, ‖κ j‖ₑ ^ 2 = 1 ∧
      ∀ Φ p, ((P.core σ l c).mat *ᵥ Φ) p = κ p.1.1 * A l c Φ (p.1.2, p.2))
    (round : ∀ l < m, ∀ c ψ, ∑ x, ∑ e : (Fin o → Bool) × β.W, F (l + 1) (P.move l c x) (leave (P.read l c) x
      fun p => A l c (alongside (tensorOfTwo (ket fun _ => false) β.adv) ψ) ((p.1, e.1), Fin.snoc p.2 e.2)) ≤ F l c ψ)
    (halt : ∀ c ψ, ∑ p, ‖ψ p‖ₑ ^ 2 * f (P.out c) ≤ F m c ψ) {μ} (law : (P.caller σ).HasLaw β.adv μ) :
    ∑' y, μ y * f y ≤ F 0 P.start (tensorOfTwo (ket fun _ => false) (tensorOfFamily fun _ => β.adv)) := by
  classical
  have step l (hl : l < m) : potential σ F (l + 1) ≤ potential σ F l := potential_succ_le smul hl fun c ψ => by
    obtain ⟨κ, unit, acts⟩ := core l hl c
    refine le_of_eq_of_le ?_ ((one_mul _).trans_le (round l hl c ψ))
    rw [← unit, ← ENNReal.tsum_mul_right, ENNReal.tsum_prod']
    refine tsum_congr fun j => ?_
    simp only [tsum_fintype, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [tsum_eq_single (P.move l c x) fun c' ne => by
      simp only [kraus_part acts, smul, ite_eq_right ne.symm]; simp]
    simp [kraus_part acts, smul]
  have all l (hl : l ≤ m) : potential σ F l ≤ potential σ F 0 := by
    induction l with
    | zero => rfl
    | succ l ih => exact (step l hl).trans (ih (by omega))
  exact (tsum_mul_le_potential halt law).trans ((all m le_rfl).trans_eq (potential_zero smul))

end

/-! ## The expected value of the future, during a job -/

variable {𝓢 : Given a o} [Fintype 𝓢.W] {adv : 𝓢.W → ℂ} {next : List (List Bool) → Y ⊕ Job a o n} {f : Y → ℝ≥0∞}
  {g : (Fin n → Bool) → ℝ≥0∞} {φ : Block 𝓢 n → ℂ} {G : List (List Bool) → ℝ≥0∞}

variable (adv) in
/-- The part of the state after the exchange of the register `k` with a fresh one in which the old one holds `w`. -/
private noncomputable def renew (k : Fin n) (w : 𝓢.W) (φ : Block 𝓢 n → ℂ) : Block 𝓢 n → ℂ :=
  fun p => φ (p.1, update p.2 k w) * adv (p.2 k)

/-- The expectation of `g` at the content of the qubits after the steps. -/
private noncomputable def rest (adv : 𝓢.W → ℂ) (g : (Fin n → Bool) → ℝ≥0∞) :
    List (Step a o n) → (Block 𝓢 n → ℂ) → ℝ≥0∞
  | [], φ => ∑ p, ‖φ p‖ₑ ^ 2 * g p.1
  | .inl k :: l, φ => ∑ w, rest adv g l (renew adv k w φ)
  | .inr h :: l, φ => rest adv g l (h.run 𝓢 φ)

/-- The steps of a job. -/
private noncomputable def Job.steps (J : Job a o n) : List (Step a o n) := (List.finRange n).map .inl ++
  (J.ops.flatMap fun g => g :: if (flag (.inr g)).isSome then [.gate 1] else []).map .inr

variable (adv next f G) in
/-- The expectation of `f` at the output, `G` standing for the later jobs. -/
private noncomputable def worth (c : Cfg) : (Block 𝓢 n → ℂ) → ℝ≥0∞ :=
  (next c.1).elim (fun y => rest adv (fun _ => f y) []) fun J =>
    rest adv (fun x => G (c.1 ++ [J.bits x])) (J.steps.drop c.2)

private theorem run_smul (h : Op a o n) (κ : ℂ) (φ : Block 𝓢 n → ℂ) : h.run 𝓢 (κ • φ) = κ • h.run 𝓢 φ :=
  (h.isLinear_run 𝓢).map_smul κ φ

private theorem rest_smul (l : List (Step a o n)) (κ : ℂ) (φ : Block 𝓢 n → ℂ) :
    rest adv g l (κ • φ) = ‖κ‖ₑ ^ 2 * rest adv g l φ := by
  fun_induction rest adv g l φ with
  | case1 φ => simp [rest, Finset.mul_sum, mul_pow, mul_assoc]
  | case2 k l φ ih =>
    simp only [rest, Finset.mul_sum, ← ih]
    exact Finset.sum_congr rfl fun w _ => congrArg _ (funext fun _ => mul_assoc ..)
  | case3 h l φ ih => rw [rest, run_smul, ih]

private theorem worth_smul (c : Cfg) (κ : ℂ) (φ : Block 𝓢 n → ℂ) :
    worth adv next f G c (κ • φ) = ‖κ‖ₑ ^ 2 * worth adv next f G c φ := by
  unfold worth; cases next c.1 <;> exact rest_smul ..

/-- The registers outside `ks` are fresh already. -/
private theorem rest_renew (one : nsq adv = 1) {ks : List (Fin n)} (h : ks.Nodup) (l : List (Step a o n))
    (ξ : (Fin n → Bool) → ℂ) {χ χ' : (Fin n → 𝓢.W) → ℂ} (h₁ : ∀ v v', (∀ k ∈ ks, v k = v' k) → χ' v = χ' v')
    (h₂ : ∀ v, χ v = χ' v * ∏ k with k ∉ ks, adv (v k)) :
    rest adv g (ks.map .inl ++ l) (tensorOfTwo ξ χ) =
      (∑ v, ‖χ v‖ₑ ^ 2) * rest adv g l (tensorOfTwo ξ (tensorOfFamily fun _ => adv)) := by
  classical
  induction ks generalizing χ χ' with
  | nil =>
    obtain rfl : χ = χ' (fun _ => 𝓢.zero) • tensorOfFamily fun _ => adv := funext fun v => by
      simp [h₂, h₁ v fun _ => 𝓢.zero, tensorOfFamily_apply]
    rw [show ∀ κ : ℂ, tensorOfTwo ξ (κ • tensorOfFamily fun _ => adv) = κ • tensorOfTwo ξ (tensorOfFamily fun _ =>
      adv) from
      fun κ => funext fun _ => mul_left_comm .., rest_smul, sum_enorm, nsq_smul]
    simp [one, ENNReal.ofReal_pow]
  | cons k ks ih =>
    have swap : Involutive fun p : 𝓢.W × (Fin n → 𝓢.W) => (p.2 k, update p.2 k p.1) := fun p => by simp
    have length : ∑ w, ∑ v, ‖χ (update v k w) * adv (v k)‖ₑ ^ 2 = ∑ v, ‖χ v‖ₑ ^ 2 := by
      rw [← Fintype.sum_prod_type', ← swap.bijective.sum_comp]
      simp [Fintype.sum_prod_type, mul_pow, ← Finset.sum_mul, ← Finset.mul_sum, sum_enorm_eq_one one]
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.cons_append, rest, ← length, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => .trans (congrArg _ (funext fun _ => mul_assoc ..))
      (ih h.2 (χ := fun v => χ (update v k w) * adv (v k)) (χ' := fun v => χ' (update v k w))
        (fun v v' e => h₁ _ _ (by grind)) fun v => ?_)
    rw [h₂, mul_assoc, show Finset.univ.filter (· ∉ ks) = insert k (Finset.univ.filter (· ∉ k :: ks)) by grind,
      Finset.prod_insert (by simp), mul_comm (adv _)]
    congr 2
    exact Finset.prod_congr rfl fun k' hk => by rw [update_of_ne (by grind)]

/-- The idle steps after the calls do nothing. -/
private theorem rest_ops (l : List (Op a o n)) (φ : Block 𝓢 n → ℂ) :
    rest adv g ((l.flatMap fun h => h :: if (flag (.inr h)).isSome then [.gate 1] else []).map .inr) φ =
      rest adv g [] (l.foldl (fun ψ h => h.run 𝓢 ψ) φ) := by
  have idle (ψ : Block 𝓢 n → ℂ) : (Op.gate 1).run 𝓢 ψ = ψ := funext fun p => by simp [Op.run, one_apply]
  induction l generalizing φ with
  | nil => rfl
  | cons h l ih =>
    rw [List.foldl_cons, ← ih, List.flatMap_cons]
    split_ifs <;> simp only [List.map_cons, List.cons_append, List.nil_append, rest, idle]

variable (𝓢 adv next f G) in
/-- `G u` bounds the expectation of `f` at the output after the outcomes `u`. -/
@[expose] def Above : Prop :=
  ∀ u, (next u).elim f (fun J => ∑ p, ‖J.final 𝓢 adv p‖ₑ ^ 2 * G (u ++ [J.bits p.1])) ≤ G u

/-- At the start of a job the qubits hold zeros. -/
private theorem Above.worth_start (one : nsq adv = 1) (hG : Above 𝓢 adv next f G) (u) (χ : (Fin n → 𝓢.W) → ℂ) :
    worth adv next f G (u, 0) (tensorOfTwo (ket fun _ => false) χ) ≤ (∑ v, ‖χ v‖ₑ ^ 2) * G u := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (hG u) _)
  unfold worth
  rcases next u with y | J
  · simp only [Sum.elim_inl, rest, tensorOfTwo_apply, Fintype.sum_prod_type, enorm_mul, mul_pow, ← Finset.mul_sum,
      ← Finset.sum_mul, sum_ket, one_mul]
  · rw [Sum.elim_inr, Sum.elim_inr, List.drop_zero, Job.steps, rest_renew one (List.nodup_finRange _) _ _ (χ' := χ)
      (fun v v' e => congrArg χ (funext fun k => e k (by simp))) (by simp), rest_ops]
    rfl

/-! ## One round -/

variable (adv) in
/-- The part of the state after a round in which the further qubits and the further register hold `e`. -/
private noncomputable def after (σ : Option Copy) (g : Option (Step a o n)) (e : (Fin o → Bool) × 𝓢.W)
    (φ : Block 𝓢 n → ℂ) : Block 𝓢 n → ℂ :=
  fun p => effect 𝓢 σ g (alongside (tensorOfTwo (ket fun _ => false) adv) φ) ((p.1, e.1), Fin.snoc p.2 e.2)

omit [Fintype 𝓢.W] in
private theorem after_renew (k e) :
    after adv none (some (.inl k)) e φ = ket (fun _ => false) e.1 • renew adv k e.2 φ := by
  have moved (h : Fin n → 𝓢.W) : Fin.init (Fin.snoc (α := fun _ => 𝓢.W) h e.2 ∘ Equiv.swap k.castSucc (.last n)) =
      update h k e.2 := funext fun i => by
    by_cases same : i = k <;> simp [Fin.init, same, Equiv.swap_apply_of_ne_of_ne, Fin.castSucc_ne_last]
  funext p
  simp [after, effect, alongside, moved, renew, tensorOfTwo_apply]
  ring

private theorem effect_op (σ) (h : Op a o n) (χ) :
    effect 𝓢 σ (some (.inr h)) (alongside χ φ) = alongside χ (h.run 𝓢 φ) :=
  funext fun p => by
    simp only [effect, alongside, Fin.snoc_last, Fin.init_snoc]
    exact congrFun (run_smul h (χ (p.1.2, p.2 (.last n))) φ) _

variable [DecidableEq 𝓢.W] (one : nsq adv = 1) (unitary : ∀ second x, IsUnitary (dir 𝓢 second false x))
include unitary

private theorem unused_alongside (σ) {χ} (unit : nsq χ = 1) :
    ∃ χ', nsq χ' = 1 ∧ ∀ φ : Block 𝓢 n → ℂ, unused 𝓢 σ (alongside χ φ) = alongside χ' φ := by
  rcases σ with _ | ⟨second, b⟩
  · exact ⟨χ, unit, fun _ => rfl⟩
  have isometry : IsUnitary (dir 𝓢 second b fun _ => false) := by
    cases b
    exacts [unitary .., (congrArg (· * _) (conjTranspose_conjTranspose _)).trans (mul_eq_one_comm.1 (unitary second _))]
  refine ⟨dir 𝓢 second b (fun _ => false) *ᵥ χ, (nsq_mulVec_of_isometry _ isometry _).trans unit,
    fun φ => funext fun p => ?_⟩
  simp only [unused, alongside, mulVec, dotProduct, Option.elim, Fin.init_update_last, update_self, Finset.sum_mul,
    mul_assoc, finsum_eq_sum_of_fintype]

include one

/-- A step that is not an exchange with a fresh register acts on the block as its operation. -/
private theorem after_op (σ) (h : Option (Op a o n)) : ∃ κ : (Fin o → Bool) × 𝓢.W → ℂ, ∑ e, ‖κ e‖ₑ ^ 2 = 1 ∧
    ∀ e (φ : Block 𝓢 n → ℂ), after adv σ (h.map .inr) e φ = κ e • h.elim φ (·.run 𝓢 φ) := by
  have fresh : nsq (tensorOfTwo (ket fun _ : Fin o => false) adv) = 1 := by simp [one]
  suffices ∃ χ, nsq χ = 1 ∧ ∀ φ : Block 𝓢 n → ℂ,
      effect 𝓢 σ (h.map .inr) (alongside (tensorOfTwo (ket fun _ => false) adv) φ) =
        alongside χ (h.elim φ (·.run 𝓢 φ)) by
    obtain ⟨χ, unit, act⟩ := this
    exact ⟨χ, sum_enorm_eq_one unit, fun e φ => funext fun p => (congrFun (act φ) _).trans (by simp [alongside])⟩
  cases h
  exacts [unused_alongside unitary σ fresh, ⟨_, fresh, fun _ => effect_op σ ..⟩]

/-- A round does not increase the expected value. -/
private theorem Above.worth_round (hG : Above 𝓢 adv next f G) (c σ) (φ : Block 𝓢 n → ℂ) :
    ∑ x, ∑ e, worth adv next f G (nxt next σ c x) (leave (rd next c) x (after adv σ (go next σ c) e φ)) ≤
      worth adv next f G c φ := by
  obtain ⟨κ, unit, nothing⟩ := after_op (n := n) one unitary σ none
  simp only [Option.map_none, Option.elim_none] at nothing
  have idle (unread : rd next c = false) (waits : go next σ c = none) :
      ∑ x, ∑ e, worth adv next f G (nxt next σ c x) (leave (rd next c) x (after adv σ (go next σ c) e φ)) ≤
        worth adv next f G c φ := by
    simp [nxt, unread, waits, nothing, leave, worth_smul, ← Finset.mul_sum, sum_ket, ← Finset.sum_mul, unit]
  rcases asks : next c.1 with y | J
  · exact idle (by simp [rd, asks]) (by simp [go, cur, asks])
  have due : cur next c = J.steps[c.2]? := by rw [cur, asks]; rfl
  rcases step : J.steps[c.2]? with _ | h
  · have read : rd next c = true := by simp [rd, due, asks, step]
    have waits : go next σ c = none := by simp [go, due, step]
    simp only [nxt, read, waits, nothing, leave, asks, ite_true, Bool.cond_true, Sum.elim_inr]
    refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun u _ =>
      hG.worth_start one (c.1 ++ [J.bits x]) _).trans_eq ?_
    simp only [worth, asks, Sum.elim_inr, List.drop_of_length_le (List.getElem?_eq_none_iff.1 step),
      rest, Fintype.sum_prod_type (f := fun p : _ × (Fin n → 𝓢.W) => _), Pi.smul_apply, enorm_smul, mul_pow,
      ← Finset.mul_sum, ← Finset.sum_mul, unit, one_mul]
  have unread : rd next c = false := by simp [rd, due, step]
  by_cases fits : flag h = σ
  swap
  · exact idle unread (by simp [go, due, step, fits])
  have goes : go next σ c = some h := by simp [go, due, step, fits]
  have before : worth adv next f G c φ = rest adv (fun x => G (c.1 ++ [J.bits x])) (h :: J.steps.drop (c.2 + 1)) φ := by
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 step
    simp only [worth, asks, Sum.elim_inr, List.getElem_cons_drop]
  have behind : worth adv next f G (c.1, c.2 + 1) =
      rest adv (fun x => G (c.1 ++ [J.bits x])) (J.steps.drop (c.2 + 1)) := by simp only [worth, asks, Sum.elim_inr]
  rcases h with k | h
  · obtain rfl : none = σ := fits
    simp [nxt, unread, goes, before, behind, leave, rest, after_renew, rest_smul, ← Finset.mul_sum, sum_ket,
      Fintype.sum_prod_type, ← Finset.sum_mul]
  · obtain ⟨κ, unit, applied⟩ := after_op one unitary σ (some h)
    simp only [Option.map_some, Option.elim_some] at applied
    simp [nxt, unread, goes, before, behind, leave, rest, applied, rest_smul, ← Finset.mul_sum, sum_ket,
      ← Finset.sum_mul, unit]

/-- P03 Lemma 18.8, first step: «the distribution of the output does not change». If the registers start in `adv`, the
expectation of `f` at the output of the circuit is at most that for the jobs one after the other. -/
theorem Plan.Obeys.tsum_mul_le {m : ℕ} {σ marks} {P : Plan 𝓢 Y n m} (obeys : P.Obeys next marks σ)
    (hG : Above 𝓢 adv next f G) {μ} (law : (P.caller σ).HasLaw adv μ) : ∑' y, μ y * f y ≤ G [] := by
  obtain ⟨v, start, read, move, halts, -, acts⟩ := obeys
  let β : HBox a o := { W := 𝓢.W, zero := 𝓢.zero, V := 1, unitary _ := .one, adv, nsq_adv := one }
  refine (le_of_potential (β := β) (C := 𝓢.circuit) (U := 𝓢.second) (P := P)
    (F := fun l c => worth adv next f G (v l c)) (fun _ _ => worth_smul _)
    (A := fun l c => effect 𝓢 (σ l) (go next (σ l) (v l c))) (fun l hl c => ?_) (fun l _ c ψ => ?_) (fun c ψ => ?_)
    law).trans ?_
  · obtain ⟨-, κ, unit, core⟩ := acts l hl c
    have few : (support fun j => ‖κ j‖ ^ 2).Finite := hasFiniteSupport_of_finsum_eq_one unit
    refine ⟨κ, ?_, fun Φ p => ?_⟩
    · rw [tsum_eq_sum (s := few.toFinset) fun j off => by simpa using off, ← ENNReal.ofReal_one, ← unit,
        finsum_eq_sum _ few, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      simp [ENNReal.ofReal_pow]
    · exact (finsum_eq_sum_of_fintype _).symm.trans (core Φ p)
  · simp only [move, read]
    exact hG.worth_round one unitary (v l c) (σ l) ψ
  · rw [worth, halts]
    rfl
  · rw [start]
    exact (hG.worth_start one [] _).trans (by simp [sum_enorm, β, one])

end Universal

end QL
