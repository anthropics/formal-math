/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Value.Worth
public import Crypto.World.Close
import Crypto.Machine.State
import Crypto.World.Weights

/-! # The worth and the value in the library's closed world -/

public section

namespace QL.Tape

open Crypto Crypto.Comp Crypto.Quantum ITree Matrix
open scoped ENNReal

variable {Ω α β : Type} {ar : Arity Ω Empty}
  {K : OracleLaw ar} {t : Comp ar.qsig α} {x : Transcript ar} {n w : ℕ} {ψ : Ket n}

/-- The answers are drawn uniformly and weighted by their probabilities; at the end comes `κ`. -/
private noncomputable def closed (K : OracleLaw ar) (κ : α → Transcript ar → Comp world ℝ) :
    Comp ar.qsig α → Transcript ar → Comp world ℝ
  | .done a, x => κ a x
  | .ask (.call o) q k, x => .ask (.call ⟨uniform (BitVec (ar.outLen o))⟩) 0#0 fun a =>
      (closed K κ (k a) (⟨o, q, a⟩ :: x)).map (2 ^ ar.outLen o * (K x o q a).toReal * ·)
  | .ask (.gate g) q k, x => .ask (.gate g) q fun r => closed K κ (k r) x
  | .ask .measure q k, x => .ask .measure q fun r => closed K κ (k r) x
  | .ask .alloc q k, x => .ask .alloc q fun r => closed K κ (k r) x
  | .ask .free q k, x => .ask .free q fun r => closed K κ (k r) x
  | .ask .., _ => abort

section
variable {κ κ' : α → Transcript ar → Comp world ℝ} {f : α → Transcript ar → ℝ}

private theorem val_closed_call (o q) (k : _ → Comp ar.qsig α) : (closed K κ (.ask (.call o) q k) x).val ψ =
    ∑ a, (K x o q a).toReal * (closed K κ (k a) (⟨o, q, a⟩ :: x)).val ψ := by
  rw [closed, Comp.val, Ex]
  refine Finset.sum_congr rfl fun a _ => ?_
  have scale := val_map_const_mul (closed K κ (k a) (⟨o, q, a⟩ :: x)) (2 ^ ar.outLen o * (K x o q a).toReal) id ψ
  simp only [id, ITree.map_id] at scale
  rw [scale]
  simp [uniform, ← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec, ← mul_assoc]

private theorem val_closed_congr (h : ∀ a y n (φ : Ket n), (κ a y).val φ = (κ' a y).val φ) :
    (closed K κ t x).val ψ = (closed K κ' t x).val ψ := by
  induction t generalizing x n with
  | done => exact h ..
  | ask e q k ih =>
    cases e
    case call => simp only [val_closed_call, ih]
    all_goals simp only [closed, Comp.val, ih]

private theorem closed_bind (t : Comp ar.qsig β) (k : β → Comp ar.qsig α) :
    closed K κ (t.bind k) x = closed K (fun b => closed K κ (k b)) t x := by
  induction t generalizing x with
  | done => rfl
  | ask e q k ih => cases e <;> simp only [ask_bind, closed, ih]

private theorem closed_rename (ρ : ℕ → ℕ) :
    closed K (fun a y => rename ρ (κ a y)) (rename ρ t) x = rename ρ (closed K κ t x) := by
  induction t generalizing x with
  | done => rfl
  | ask e q k ih => cases e <;> simp [closed, renameQuery, ih]

private theorem closed_of_coherent (F : ar.qsig.QOracle) (h : t.Coherent) :
    closed K κ t x = (close F t).bind (κ · x) := by
  induction t with
  | done => rfl
  | ask e q k ih =>
    have next (r) : Coherent (k r) := (h.next r).mono fun _ _ => (Nat.le_add_left ..).trans
    cases e
    case qcall o | idle o => exact o.elim
    case abort => simp [closed, close]
    case call => simpa [Eff.count] using (h.next 0).exists
    all_goals exact congrArg (ITree.ask _ _) (funext fun r => ih r (next r))

private theorem scoped_closed {top : ℕ} (h : ScopedFrom w top t) :
    ScopedFrom w top (closed K (fun a y => .done (f a y)) t x) := by
  induction t generalizing top x with
  | done => exact h
  | ask e q k ih =>
    cases e with
    | qcall o | idle o => exact o.elim
    | call => exact fun r => scopedFrom_map.2 (ih r (h r))
    | gate => exact ⟨h.1, h.2.1, ih _ h.2.2⟩
    | measure => exact ⟨h.1, fun r => ih r (h.2 r)⟩
    | free => exact ⟨h.1, ih _ h.2⟩
    | alloc => exact ih _ h
    | abort => trivial

private theorem val_closed_nonneg (hf : ∀ a y, 0 ≤ f a y) : 0 ≤ (closed K (fun a y => .done (f a y)) t x).val ψ := by
  induction t generalizing x n with
  | done => exact mul_nonneg (hf ..) (nsq_nonneg ψ)
  | ask e q k ih =>
    cases e
    case call => exact val_closed_call .. ▸ Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (ih _)
    case measure | free => exact Finset.sum_nonneg fun _ _ => ih _
    case gate | alloc => exact ih _
    all_goals rfl

/-- For real payoffs the worth is the library's value, divided by the squared norm of the state. -/
private theorem worth_mul_nsq (hf : ∀ a y, 0 ≤ f a y) : worth K t (fun a y => .ofReal (f a y)) x ψ * .ofReal (nsq ψ) =
    .ofReal ((closed K (fun a y => .done (f a y)) t x).val ψ) := by
  induction t generalizing x n with
  | done => exact (ENNReal.ofReal_mul (hf ..)).symm
  | ask e q k ih =>
    by_cases zero : nsq ψ = 0
    · simp [eq_zero_of_nsq zero, nsq_zero]
    simp only [worth] at ih
    cases e
    case call o =>
      rw [val_closed_call,
        ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (val_closed_nonneg hf)]
      simp only [worth, val, drawn, Finset.sum_mul, mul_assoc, ih, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    case measure | free =>
      simp only [worth, val, drawn, closed, Comp.val, live_of_ne zero, Finset.sum_mul,
        ENNReal.ofReal_sum_of_nonneg fun _ _ => val_closed_nonneg hf, ← ih]
      exact Finset.sum_congr rfl fun _ _ => by rw [mul_right_comm, share_mul _ zero, mul_comm]
    case gate => simp only [worth, val, drawn, closed, Comp.val, live_of_ne zero, ← ih, nsq_onWires_gate]
    case alloc => simp only [worth, val, drawn, closed, Comp.val, live_of_ne zero, ← ih, nsq_extendK_mulVec]
    all_goals simp [worth, val, drawn, closed]

end

/-- Two functionals that are continuous from below and agree on real payoffs agree. -/
private theorem eq_of_real {A B : (α → Transcript ar → ℝ≥0∞) → ℝ≥0∞}
    (hA : ∀ f : ℕ → _, Monotone f → A (⨆ j, f j) = ⨆ j, A (f j))
    (hB : ∀ f : ℕ → _, Monotone f → B (⨆ j, f j) = ⨆ j, B (f j))
    (h : ∀ g : α → Transcript ar → ℝ, (∀ a y, 0 ≤ g a y) →
      (A fun a y => .ofReal (g a y)) = B fun a y => .ofReal (g a y)) (f) : A f = B f := by
  let cut (j : ℕ) (a y) : ℝ≥0∞ := min (f a y) j
  have mono : Monotone cut := fun _ _ le _ _ => min_le_min le_rfl (Nat.cast_le.2 le)
  have sup : f = ⨆ j, cut j := by
    funext a y
    simp only [iSup_apply, cut, ← inf_iSup_eq, ENNReal.iSup_natCast, le_top, inf_of_le_left]
  have real (j) : cut j = fun a y => .ofReal (cut j a y).toReal := by
    funext a y
    exact (ENNReal.ofReal_toReal (min_lt_of_right_lt (ENNReal.natCast_lt_top j)).ne).symm
  rw [sup, hA _ mono, hB _ mono]
  exact iSup_congr fun j => by rw [real j]; exact h _ fun _ _ => ENNReal.toReal_nonneg

private theorem cancel_nsq {a b : ℝ≥0∞} (h : a * .ofReal (nsq (live ψ)) = b * .ofReal (nsq (live ψ))) : a = b :=
  (ENNReal.mul_left_inj (by simpa using (nsq_nonneg _).lt_of_ne' (nsq_live ψ)) ENNReal.ofReal_ne_top).1 h

private theorem onWires_scalar {ρ : ℕ → ℕ} (hρ : IsPlacement w n ρ) (c : ℂ) :
    onWires (c • 1 : Matrix (BitVec w) _ ℂ) (fun j => ρ j) n = c • 1 := by
  rw [← onWires_one (n := n) fun j : Fin w => ρ j, onWires_placement hρ, onWires_placement hρ]
  ext; simp only [Lens.lift_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero]

variable {f : β → Transcript ar → ℝ≥0∞}

/-- A first part without calls that leaves the qubits as they are and returns `a i` with probability `‖c i‖²`. -/
theorem worth_bind_of_acts {ι : Type} [Fintype ι] {F : ar.qsig.QOracle} {c : ι → ℂ} {a : ι → α} {ρ : ℕ → ℕ}
    (hc : t.Coherent) (h : Acts w (close F t) (fun i => c i • 1) a) (hρ : IsPlacement w n ρ) (k : α → Comp ar.qsig β) :
    worth K ((rename ρ t).bind k) f x ψ = ∑ i, .ofReal (‖c i‖ ^ 2) * worth K (k (a i)) f x ψ := by
  refine eq_of_real (A := fun f => worth K _ f x ψ)
    (B := fun f => ∑ i, .ofReal (‖c i‖ ^ 2) * worth K (k (a i)) f x ψ) (fun _ => worth_iSup)
    (fun f hf => ?_) (fun g hg => ?_) f
  · simp only [worth_iSup hf, ENNReal.mul_iSup]
    exact ENNReal.finsetSum_iSup_of_monotone fun i j j' le => mul_le_mul_right (worth_mono fun _ a _ => hf le a) _
  have renamed : Coherent (rename ρ t) := by simpa only [CallsLe, all_rename, Trace.weight_rename] using hc
  refine cancel_nsq (ψ := ψ) ?_
  rw [← worth_live, worth_mul_nsq hg, closed_bind, closed_of_coherent F renamed, close_rename, h n ρ hρ,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => val_closed_nonneg hg, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have scalar : onWires (c i • 1 : Matrix (BitVec w) _ ℂ) (fun j => ρ j) n *ᵥ live ψ = c i • live ψ := by
    rw [onWires_scalar hρ, smul_mulVec, one_mulVec]
  rw [scalar, ← worth_mul_nsq hg, nsq_smul, ENNReal.ofReal_mul (by positivity)]
  by_cases zero : c i = 0
  · simp [zero]
  · rw [worth_smul zero, worth_live]; ring

private theorem val_shift_extend {t : Comp world ℝ} (ht : t.Scoped w) (h : nsq ψ ≠ 0) :
    (rename (· + n) t).val (extendK n w *ᵥ ψ) = t.val (Ket.zero w) * nsq ψ := by
  have trace : (proj ψ).trace = nsq ψ := by
    simp [proj, Matrix.trace, nsq, vecMulVec_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have idle := valOn_embed ((nsq ψ : ℂ)⁻¹ • proj ψ) (by simp [trace, h]) (K := ⟨w, .basis 0⟩) ht
  have kron : QState.kron ((nsq ψ : ℂ)⁻¹ • proj ψ) (.basis 0) = (nsq ψ)⁻¹ • (proj ψ).kron (.basis (0 : BitVec w)) := by
    ext; simp [QState.kron, mul_assoc]
  rw [← valOn_proj, ← valOn_proj, proj_single, ← idle, ← conj_proj, ← extend_eq_conj, extend_eq_kron, QBank.embed, kron]
  simp only [valOn, Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul]
  field_simp

/-- A computation on fresh qubits does not see the others. -/
theorem worth_fresh {t : Comp ar.qsig β} (ht : t.Scoped w) :
    worth K (withQubits w (rename (· + n) t)) f x ψ = worth K t f x (Ket.zero w) := by
  refine eq_of_real (A := fun f => worth K _ f x ψ) (B := fun f => worth K t f x _)
    (fun _ => worth_iSup) (fun _ => worth_iSup) (fun g hg => ?_) f
  refine cancel_nsq (ψ := ψ) ?_
  have start := worth_mul_nsq (K := K) (t := t) (x := x) (ψ := Ket.zero w) hg
  rw [nsq_pi_single, ENNReal.ofReal_one, mul_one] at start
  rw [← worth_live, worth_mul_nsq hg, start, ← ENNReal.ofReal_mul (val_closed_nonneg hg),
    ← val_shift_extend (scoped_closed ht) (nsq_live ψ), ← closed_rename]
  have alloc (κ : Unit → Transcript ar → Comp world ℝ) : closed K κ (alloc w) x = (alloc w).bind (κ · x) := by
    unfold Comp.alloc; split <;> rfl
  have free (κ : Unit → Transcript ar → Comp world ℝ) (y) : closed K κ (free w) y = (free w).bind (κ · y) := by
    unfold Comp.free; split <;> rfl
  simp only [withQubits, closed_bind, alloc, val_alloc]
  refine congrArg _ (val_closed_congr fun a y m φ => ?_)
  simp only [closed_bind, free, val_free, closed, rename_done, Comp.val_done, ← Finset.mul_sum,
    nsq_traceK_sum (Nat.sub_le m w) φ]

/-! ## One oracle -/

theorem _root_.QL.sum_map_ofReal_mul {l : List α} {w f : α → ℝ} (hw : ∀ a ∈ l, 0 ≤ w a) (hf : ∀ a, 0 ≤ f a) :
    (l.map fun a => ENNReal.ofReal (w a) * .ofReal (f a)).sum = .ofReal (l.map fun a => w a * f a).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ⟨h, h'⟩ := List.forall_mem_cons.1 hw
    simp [ih h', ENNReal.ofReal_mul h, ENNReal.ofReal_add (mul_nonneg h (hf a))
      (List.sum_nonneg (List.forall_mem_map.2 fun b hb => mul_nonneg (h' b hb) (hf b)))]

/-- The oracle `O` as a law. -/
@[expose] noncomputable def surely (O : Oracle ar) : OracleLaw ar := fun x o q => .pure (O o x q)

theorem worth_surely_call {O : Oracle ar} (o q) (k : _ → Comp ar.qsig β) :
    worth (surely O) (.ask (.call o) q k) f x ψ = worth (surely O) (k (O o x q)) f (⟨o, q, O o x q⟩ :: x) ψ := by
  simp [worth_call, surely, PMF.pure_apply]

private theorem val_closed_surely (O : Oracle ar) (R : QOracle ar) (g : α → Transcript ar → ℝ) (top : ℕ) :
    (closed (surely O) (fun a y => .done (g a y)) t x).val ψ =
      Comp.val ((simulate (O.handler R) top t x).bind fun r => .done (g r.1 r.2)) ψ := by
  induction t generalizing top x n with
  | done => rfl
  | ask e q k ih =>
    cases e
    case qcall o | idle o => exact o.elim
    case abort => simp [closed, simulate]
    case call o =>
      rw [val_closed_call, Finset.sum_eq_single (O o x q) (fun a _ ha => by simp [surely, ha]) (by simp)]
      simp only [surely, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
      exact ih (O o x q) top
    case measure | free => exact Finset.sum_congr rfl fun _ _ => ih ..
    all_goals exact ih ..

private theorem sum_map_iSup {l : List α} {c : α → ℝ≥0∞} {f : ℕ → α → ℝ≥0∞} (hf : Monotone f) :
    (l.map fun a => c a * (⨆ j, f j) a).sum = ⨆ j, (l.map fun a => c a * f j a).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [iSup_apply, ENNReal.mul_iSup]
    refine ENNReal.iSup_add_iSup_of_monotone (fun _ _ le => mul_le_mul_right (hf le a) _) fun _ _ le => ?_
    exact List.sum_le_sum fun b _ => mul_le_mul_right (hf le b) _

open scoped ComplexOrder in
/-- Against one oracle the worth is the sum over the branches. -/
theorem sum_branches_eq_worth (O : Oracle ar) (R : QOracle ar) {t : Comp ar.qsig β} (ht : t.Scoped w) :
    ((branches O R t ⟨w, .basis 0⟩ x).map fun b => .ofReal b.2.1.qs.trace.re * f b.1 b.2.2).sum =
      worth (surely O) t f x (Ket.zero w) := by
  refine eq_of_real (A := fun f => ((branches O R t ⟨w, .basis 0⟩ x).map fun b =>
    .ofReal b.2.1.qs.trace.re * f b.1 b.2.2).sum) (B := fun f => worth (surely O) t f x _)
    (fun f hf => ?_) (fun _ => worth_iSup) (fun g hg => ?_) f
  · simpa only [iSup_apply] using
      sum_map_iSup (f := fun j (b : β × QBank × _) => f j b.1 b.2.2) fun _ _ le b => hf le _ _
  have value := worth_mul_nsq (K := surely O) (t := t) (x := x) (ψ := Ket.zero w) hg
  rw [nsq_pi_single, ENNReal.ofReal_one, mul_one, val_closed_surely O R g w, ← valOn_proj, proj_single,
    ← sum_branches O R (K := ⟨w, .basis 0⟩) ht rfl] at value
  have pos (b) (hb : b ∈ branches O R t ⟨w, .basis 0⟩ x) : 0 ≤ b.2.1.qs.trace.re :=
    have start : (proj (Ket.zero w)).PosSemidef := posSemidef_vecMulVec_self_star _
    have state := posSemidef_branches t x (K := ⟨w, _⟩) (proj_single (0 : BitVec w) ▸ start) b hb
    (Complex.nonneg_iff.1 state.trace_nonneg).1
  rw [value]
  simpa only [valOn_done] using sum_map_ofReal_mul pos fun b => hg b.1 b.2.2

end QL.Tape
