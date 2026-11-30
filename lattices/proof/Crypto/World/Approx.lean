/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Quantum.Norm
public import Crypto.World.Instrument
import Crypto.World.Density
public import Crypto.Comp.Trace

/-! # Approximate couplings: the hybrid argument

`Approx ε w R s t`: replacing `t` by `s` moves the probability of any later event by at most `ε`. The errors of the
answers of a handler add up over the calls of the computation it serves. -/

namespace Crypto.Comp

open ITree Quantum Matrix
open scoped Matrix.Norms.L2Operator

variable {α β σ τ : Type} {w : ℕ} {ε : ℝ}

/-! ## Probabilities -/

/-- A probability is Lipschitz in the state. -/
theorem abs_val_sub_le_of_mem {t : Comp world ℝ} (h : ∀ ψ : Ket w, 0 ≤ val t ψ ∧ val t ψ ≤ nsq ψ)
    (ψ φ : Ket w) : |val t ψ - val t φ| ≤ knorm (ψ - φ) * knorm (ψ + φ) := by
  have le (x : Ket w) : val t x ≤ knorm x ^ 2 := nsq_eq_sq_knorm x ▸ (h x).2
  have := discrim_le_zero (a := val t (ψ - φ)) (b := 2 * (val t ψ - val t φ)) (c := val t (ψ + φ)) fun τ => by
    convert (h ((τ : ℂ) • (ψ - φ) + (ψ + φ))).1 using 1
    simp [val_eq_obs, mulVec_add, mulVec_sub, mulVec_smul, star_sub, star_add]; ring
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (knorm_nonneg _) (knorm_nonneg _)) |> abs_le.2
  rw [discrim] at this
  nlinarith [mul_le_mul (le (ψ - φ)) (le (ψ + φ)) (h _).1 (sq_nonneg _)]

/-- The value is a probability. -/
@[expose] public def Chance (t : Comp world ℝ) : Prop := ∀ n (ψ : Ket n), 0 ≤ t.val ψ ∧ t.val ψ ≤ nsq ψ

namespace Chance

public theorem done {r : ℝ} (h : 0 ≤ r ∧ r ≤ 1) : Chance (.done r) := fun _ ψ =>
  ⟨mul_nonneg h.1 (nsq_nonneg ψ), mul_le_of_le_one_left (nsq_nonneg ψ) h.2⟩

public theorem bind (t : Comp world α) {k : α → Comp world ℝ} (h : ∀ a, Chance (k a)) : Chance (t.bind k) := by
  refine fun n ψ => ⟨?_, ?_⟩
  · simpa using val_bind_mono (t := t) (k := fun _ => .done 0) (fun _ a _ n ψ => by simpa using (h a n ψ).1) ψ
  · refine (val_bind_mono (l := fun _ => .done 1) (fun _ a _ n ψ => by simpa using (h a n ψ).2) ψ).trans ?_
    simpa using val_one_le t ψ

end Chance

/-! ## Approximate couplings -/

/-- However placed, continuations within `δ` on related results give values within `δ + ε`. -/
@[expose] public def Approx (ε : ℝ) (w : ℕ) (R : α → β → Prop) (s : Comp world α) (t : Comp world β) : Prop :=
  ∀ top ρ, IsPlacement w top ρ → ∀ (k : α → Comp world ℝ) (l : β → Comp world ℝ) (δ : ℝ), 0 ≤ δ →
    (∀ a, Chance (k a)) → (∀ b, Chance (l b)) →
    (∀ a b, R a b → ∀ ψ : Ket top, |(k a).val ψ - (l b).val ψ| ≤ δ * nsq ψ) →
      ∀ ψ : Ket top, |val ((rename ρ s).bind k) ψ - val ((rename ρ t).bind l) ψ| ≤ (δ + ε) * nsq ψ

variable {R : α → β → Prop} {s : Comp world α} {t : Comp world β}

/-- A computation worth `δ` more than `u`. -/
noncomputable def plus (u : Comp world ℝ) (δ : ℝ) : Comp world ℝ :=
  (sample (uniform Bool)).bind fun b => if b then u.map (2 * ·) else .done (2 * δ)

theorem val_plus (u : Comp world ℝ) (δ : ℝ) {n : ℕ} (ψ : Ket n) : val (plus u δ) ψ = val u ψ + δ * nsq ψ := by
  have := val_map_const_mul u 2 id ψ
  simp_all [plus]; ring

theorem Coupled.val_le_add (h : Coupled w R s t) {top ρ} (hρ : IsPlacement w top ρ) {k : α → Comp world ℝ}
    {l : β → Comp world ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hk : ∀ a b, R a b → ∀ ψ : Ket top, (k a).val ψ ≤ (l b).val ψ + δ * nsq ψ) (ψ : Ket top) :
    val ((rename ρ s).bind k) ψ ≤ val ((rename ρ t).bind l) ψ + δ * nsq ψ := by
  refine (h top ρ hρ k (fun b => plus (l b) δ) (fun a b r ψ => val_plus .. ▸ hk a b r ψ) ψ).trans ?_
  rw [val_bind_sum (fun _ => 1) _ (k := fun i b => cond i (l b) (.done δ)) fun _ _ _ => by simp [val_plus]]
  simpa using val_map_le (t := Comp.rename ρ t) hδ (fun _ _ _ => le_rfl) ψ

public theorem Coupled.approx (h : Coupled w R s t) : Approx 0 w R s t := fun top ρ hρ k l δ hδ _ _ hk ψ => by
  have le := h.val_le_add hρ hδ (fun a b r ψ => by linarith [(abs_le.1 (hk a b r ψ)).2]) (k := k) (l := l) ψ
  have ge := h.symm.val_le_add hρ hδ (fun b a r ψ => by linarith [(abs_le.1 (hk a b r ψ)).1]) (k := l) (l := k) ψ
  rw [add_zero, abs_le]
  constructor <;> linarith

namespace Approx

public theorem mono {R' : α → β → Prop} {ε' : ℝ} (h : Approx ε w R s t) (hR : ∀ a b, R a b → R' a b) (le : ε ≤ ε') :
    Approx ε' w R' s t := fun top ρ hρ k l δ hδ ck cl hk ψ =>
  (h top ρ hρ k l δ hδ ck cl (fun a b r => hk a b (hR a b r)) ψ).trans
    (mul_le_mul_of_nonneg_right (by linarith) (nsq_nonneg ψ))

public theorem map {α' β' : Type} {R' : α' → β' → Prop} {f : α → α'} {g : β → β'}
    (h : Approx ε w (fun a b => R' (f a) (g b)) s t) : Approx ε w R' (s.map f) (t.map g) :=
  fun top ρ hρ k l δ hδ ck cl hk ψ => by
    simpa only [rename_map, bind_map] using
      h top ρ hρ _ _ δ hδ (fun a => ck (f a)) (fun b => cl (g b)) (fun a b => hk (f a) (g b)) ψ

public theorem abs_val_sub_le (h : Approx ε w R s t) {f : α → ℝ} {g : β → ℝ} (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1)
    (hg : ∀ b, 0 ≤ g b ∧ g b ≤ 1) (e : ∀ a b, R a b → f a = g b) (ψ : Ket w) :
    |val (s.map f) ψ - val (t.map g) ψ| ≤ ε * nsq ψ := by
  simpa using h w id (isPlacement_id w) (fun a => .done (f a)) (fun b => .done (g b)) 0 le_rfl
    (fun a => .done (hf a)) (fun b => .done (hg b)) (fun a b r _ => by simp [e a b r]) ψ

/-- An answer that is right except with probability `ε`. -/
public theorem of_chance {b : β} (hs : Scoped 0 s) (good : α → Prop) [DecidablePred good]
    (hR : ∀ a, good a → R a b) (h : 1 - ε ≤ val (s.map fun a => if good a then 1 else 0) (Ket.zero 0)) :
    Approx ε 0 R s (.done b) := by
  intro top ρ hρ k l δ hδ ck cl hk ψ
  rw [Scoped.val_bind_zero hs hρ, rename_done, done_bind]
  have one := (val_one_le s (Ket.zero 0)).trans_eq (nsq_pi_single _)
  have pos := nsq_nonneg ψ
  obtain ⟨lo, hi⟩ := cl b top ψ
  have near a (g : good a) := abs_le.1 (hk a b (hR a g) ψ)
  set p := val (s.map fun a => if good a then 1 else 0) (Ket.zero 0)
  have le : p ≤ 1 := (val_map_mono (fun _ _ _ => by split <;> norm_num) _).trans one
  have below : ((l b).val ψ - δ * nsq ψ) * p ≤ val (s.map fun a => val (k a) ψ) (Ket.zero 0) :=
    (val_map_const_mul ..).ge.trans (val_map_mono (fun _ a _ => by
      split
      exacts [by linarith [(near a ‹_›).1], by simpa using (ck a top ψ).1]) _)
  have above : val (s.map fun a => val (k a) ψ) (Ket.zero 0) ≤
      nsq ψ * val (s.map fun _ => 1) (Ket.zero 0) + ((l b).val ψ + δ * nsq ψ - nsq ψ) * p := by
    rw [← val_map_const_mul, ← val_map_const_mul, ← val_map_add]
    refine val_map_mono (fun _ a _ => ?_) _
    split
    exacts [by linarith [(near a ‹_›).2], by simpa using (ck a top ψ).2]
  have slack := mul_nonneg hδ pos
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 le) slack, mul_nonneg (sub_nonneg.2 le) lo,
    mul_nonneg (sub_nonneg.2 le) (sub_nonneg.2 hi), mul_le_mul_of_nonneg_left one pos,
    mul_nonneg pos (show 0 ≤ ε - (1 - p) by linarith)]

/-- An operator on new qubits that, from zero, is close to leaving them alone. -/
public theorem withQubits {m : ℕ} {V : Matrix (BitVec (w + m)) (BitVec (w + m)) ℂ}
    {U : Matrix (BitVec w) (BitVec w) ℂ} {a : α} {b : β} (hs : Applies (w + m) s V a) (ht : Applies w t U b)
    (hV : Vᴴ * V = 1) (hU : Uᴴ * U = 1) (hε : 0 ≤ ε)
    (close : ∀ ψ, knorm ((V * extendK w m - extendK w m * U) *ᵥ ψ) ≤ ε * knorm ψ) (r : R a b) :
    Approx (2 * ε) w R (withQubits m s) t := by
  intro top ρ hρ k l δ _ ck _ hk ψ
  simp only [Comp.withQubits, rename_bind, rename_alloc, rename_free, rename_done, ITree.bind_assoc, done_bind,
    val_alloc, hs _ ρ (hρ.add m), ht _ ρ hρ, Fintype.sum_unique]
  have far := knorm_onWires_extendK hε close hρ ψ
  have normV := (knorm_mulVec_of_isometry _ (onWires_unitary hV (fun j => ρ j) (n := top + m)) _).trans
    (knorm_mulVec_of_isometry _ (extendK_isometry top m) ψ)
  have normU := knorm_mulVec_of_isometry _ (onWires_unitary hU (fun j => ρ j) (n := top)) ψ
  generalize onWires V _ _ *ᵥ _ = x, onWires U _ _ *ᵥ _ = y at *
  have first := abs_val_sub_le_of_mem (Chance.bind (free m) (fun _ => ck a) _) x (extendK top m *ᵥ y)
  have sum := knorm_add_le x (extendK top m *ᵥ y)
  rw [knorm_mulVec_of_isometry _ (extendK_isometry top m), normV, normU] at sum
  have second := hk a b r y
  rw [nsq_eq_sq_knorm, normU, ← val_free_glue (fun _ => k a) 0#m y, ← extendK] at second
  refine ((abs_sub_le ..).trans (add_le_add first second)).trans ?_
  rw [nsq_eq_sq_knorm]
  nlinarith [mul_le_mul far sum (knorm_nonneg _) (mul_nonneg hε (knorm_nonneg ψ))]

end Approx

/-! ## The hybrid argument -/

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ}

/-- From related states the handlers give answers within `ε`. -/
public structure Handler.Approx (ε : ℝ) (S : σ → τ → Prop) (H : Handler Θ world σ) (G : Handler Θ world τ) : Prop where
  own : H.own = G.own
  call : ∀ o q s u, S s u → Comp.Approx ε G.own (fun a b => a.1 = b.1 ∧ S a.2 b.2) (H.call o q s) (G.call o q u)
  qcall : ∀ o s u, S s u → Comp.Approx ε (Θ.block o + G.own) S (H.qcall o s) (G.qcall o u)
  silent : H.Silent ∧ G.Silent := by exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The hybrid argument. -/
public theorem Approx.simulate {S : σ → τ → Prop} {H : Handler Θ world σ} {G : Handler Θ world τ}
    (h : H.Approx ε S G) (hε : 0 ≤ ε) {t : Comp Θ α} (ht : Scoped w t) {q : ℕ} (calls : t.CallsWithin (fun _ => 1) q)
    {s : σ} {u : τ} (hs : S s u) :
    Approx (q * ε) (w + G.own) (fun a b => a.1 = b.1 ∧ S a.2 b.2) (simulate H w t s) (simulate G w t u) := by
  intro top ρ hρ k l δ hδ ck cl hk
  -- The grade is the number of calls that are left.
  let T (q n : ℕ) (f : Unit → Comp world ℝ) (g : Comp world ℝ) :=
    ∀ ψ : Ket n, |val (f ()) ψ - val g ψ| ≤ (δ + q * ε) * nsq ψ
  have answer {α β w} {R : α → β → Prop} {R' : α → ℕ → β → Prop} {s t q} (near : Approx ε w R s t)
      (left : ∀ a b, R a b → R' a q b) : Lifts Chance T w R' (q + 1) (fun _ => s) t := fun top ρ hρ k l ck cl hk ψ => by
    simpa only [Nat.cast_succ, add_one_mul, add_assoc] using
      near top ρ hρ (k ()) l (δ + q * ε) (by positivity) (ck ()) cl (fun a b r => hk a q b (left a b r)) ψ
  refine Lifts.simulate (T := T) (H := fun _ => H) (fun t => .bind t) (fun q n e x k l hk ψ => ?ask)
    (fun t s q u => S s u ∧ t.CallsWithin (fun _ => 1) q) (fun _ => h.own) (fun o x κ s q u ⟨hs, calls⟩ => ?call)
    (fun o x κ s q u ⟨hs, calls⟩ => ?qcall)
    (fun e x κ s q u _ _ ⟨hs, calls⟩ r => ⟨hs, (calls.2 r).mono (Nat.sub_le ..)⟩) ht ⟨hs, calls⟩
    (h.silent.imp_left fun h _ => h) top ρ hρ (fun _ => k) l (fun _ => ck) cl fun a q b r ψ =>
      (hk a b ⟨r.1, r.2.1⟩ ψ).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (nsq_nonneg ψ))
  case ask =>
    simp only [T, abs_sub_le_iff, sub_le_iff_le_add'] at hk ⊢
    exact ⟨val_ask_le_add (by positivity) (fun r ψ => (hk r ψ).1) ψ,
      val_ask_le_add (by positivity) (fun r ψ => (hk r ψ).2) ψ⟩
  all_goals obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' calls.1
  case call => exact answer (h.call o x s u hs) fun a _ r => ⟨r.1, r.2, calls.2 a.1⟩
  case qcall => exact answer (h.qcall o s u hs) fun _ _ r => ⟨r, calls.2 ()⟩

end Crypto.Comp
