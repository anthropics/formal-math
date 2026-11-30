/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Simulate
public import Crypto.Quantum.Kraus
public import Crypto.Probability.Basic

/-! # Closed computations and their value

Over the signature `world` nothing is left to answer: a classical call draws from a distribution, a coherent call
applies a function. A closed computation with real results has an expected result from every pure state (`val`); it is
the expectation of an observable (`obs`), which also gives it on density operators. -/

namespace Crypto

open Matrix Quantum ITree

/-- A distribution on the bit strings of some width. -/
public structure BitDist : Type where
  {n : ℕ}
  μ : Distribution (BitVec n)

/-- A function between bit strings of some widths. -/
public structure BitFun : Type where
  {a b : ℕ}
  f : BitVec a → BitVec b

/-- The closed signature: draw from any distribution, apply any function coherently. -/
public abbrev world : QSig BitDist BitFun := ⟨fun _ => 0, (·.n), (·.a), (·.b)⟩

namespace Comp

variable {α β : Type} {n : ℕ}

/-- The expected result from the state `ψ`; aborted paths pay nothing. -/
@[expose] public noncomputable def val : Comp world ℝ → {n : ℕ} → Ket n → ℝ
  | .done r, _, ψ => r * nsq ψ
  | .ask (.call D) _ k, _, ψ => Ex D.μ fun x => val (k x) ψ
  | .ask (.qcall F) q k, n, ψ => val (k ()) (onWires (oracleU F.f) q n *ᵥ ψ)
  | .ask (.idle _) _ k, _, ψ => val (k ()) ψ
  | .ask (.gate g) q k, n, ψ => val (k ()) (onWires g.mat q n *ᵥ ψ)
  | .ask .measure q k, _, ψ => ∑ b, val (k b) (measP q b *ᵥ ψ)
  | .ask .alloc m k, n, ψ => val (k ()) (extendK n m *ᵥ ψ)
  | .ask .free m k, n, ψ => ∑ z, val (k ()) (traceK (n - m) n z *ᵥ ψ)
  | .ask .abort _ _, _, _ => 0

/-- The observable whose expectation is the value, on `n` qubits. -/
@[expose] public noncomputable def obs : Comp world ℝ → (n : ℕ) → Matrix (BitVec n) (BitVec n) ℂ
  | .done r, _ => (r : ℂ) • 1
  | .ask (.call D) _ k, n => ∑ x, (D.μ.mass x : ℂ) • obs (k x) n
  | .ask (.qcall F) q k, n => (onWires (oracleU F.f) q n)ᴴ * obs (k ()) n * onWires (oracleU F.f) q n
  | .ask (.idle _) _ k, n => obs (k ()) n
  | .ask (.gate g) q k, n => (onWires g.mat q n)ᴴ * obs (k ()) n * onWires g.mat q n
  | .ask .measure q k, n => ∑ b, (measP q b)ᴴ * obs (k b) n * measP q b
  | .ask .alloc m k, n => (extendK n m)ᴴ * obs (k ()) (n + m) * extendK n m
  | .ask .free m k, n => ∑ z, (traceK (n - m) n z)ᴴ * obs (k ()) (n - m) * traceK (n - m) n z
  | .ask .abort _ _, _ => 0

public theorem val_eq_obs (t : Comp world ℝ) (ψ : Ket n) : t.val ψ = (star ψ ⬝ᵥ t.obs n *ᵥ ψ).re := by
  induction t generalizing n with
  | done r => simp [val, obs, nsq_eq_re_dot, smul_mulVec]
  | ask e q k ih =>
    cases e <;> simp only [val, obs, ih, dot_conj, sum_mulVec, dotProduct_sum, Complex.re_sum]
    · simp [Ex, smul_mulVec]
    · simp

@[simp] public theorem val_done (r : ℝ) (ψ : Ket n) : val (.done r) ψ = r * nsq ψ := rfl

@[simp] public theorem val_abort (ψ : Ket n) : val abort ψ = 0 := rfl

@[simp] public theorem val_zero (t : Comp world ℝ) : t.val (0 : Ket n) = 0 := by simp [val_eq_obs]

@[simp] public theorem val_alloc (m : ℕ) (k : Unit → Comp world ℝ) (ψ : Ket n) :
    val ((alloc m).bind k) ψ = val (k ()) (extendK n m *ᵥ ψ) := by
  unfold alloc; split
  · subst m; rw [extendK_zero, one_mulVec]; rfl
  · rfl

@[simp] public theorem val_free (m : ℕ) (k : Unit → Comp world ℝ) (ψ : Ket n) :
    val ((free m).bind k) ψ = ∑ z, val (k ()) (traceK (n - m) n z *ᵥ ψ) := by
  unfold free; split
  · subst m; simp [traceK_self, ← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec]
  · rfl

/-! ## The value is a positive linear functional of the continuation's values -/

/-- An inequality between combinations of values passes through an effect … -/
theorem sum_val_ask_nonneg {ι : Type} [Fintype ι] (c : ι → ℝ) (e : Eff BitDist BitFun) (q : world.effects.In e)
    (k : ι → world.effects.Out e → Comp world ℝ)
    (h : ∀ r (ψ : Ket (topAfter n e q)), 0 ≤ ∑ i, c i * (k i r).val ψ) (ψ : Ket n) :
    0 ≤ ∑ i, c i * val (.ask e q (k i)) ψ := by
  cases e <;> simp only [val, Finset.mul_sum, mul_zero, Finset.sum_const_zero, le_refl]
  case call => simp only [← Ex_const_mul, ← Ex_sum]; exact Ex_nonneg _ fun x => h x ψ
  case measure | free => rw [Finset.sum_comm]; exact Finset.sum_nonneg fun _ _ => h _ _
  all_goals exact h _ _

/-- … and through a computation. -/
theorem sum_val_bind_nonneg {ι : Type} [Fintype ι] (c : ι → ℝ) (t : Comp world α) (k : ι → α → Comp world ℝ)
    (h : ∀ es a, t.Path es a → ∀ n (ψ : Ket n), 0 ≤ ∑ i, c i * (k i a).val ψ) (ψ : Ket n) :
    0 ≤ ∑ i, c i * val (t.bind (k i)) ψ := by
  induction t generalizing n with
  | done a => exact h _ a (.done a) n ψ
  | ask e q k ih => exact sum_val_ask_nonneg c e q _ (fun r => ih r fun _ _ p => h _ _ (.ask r p)) ψ

public theorem val_ask_mono {e : Eff BitDist BitFun} {q : world.effects.In e} {k l : world.effects.Out e → Comp world ℝ}
    (h : ∀ r (ψ : Ket (topAfter n e q)), (k r).val ψ ≤ (l r).val ψ) (ψ : Ket n) :
    val (.ask e q k) ψ ≤ val (.ask e q l) ψ := by
  simpa using sum_val_ask_nonneg (fun b => cond b 1 (-1)) e q (cond · l k) (by simpa using h) ψ

public theorem val_bind_mono {t : Comp world α} {k l : α → Comp world ℝ}
    (h : ∀ es a, t.Path es a → ∀ n (ψ : Ket n), (k a).val ψ ≤ (l a).val ψ) (ψ : Ket n) :
    val (t.bind k) ψ ≤ val (t.bind l) ψ := by
  simpa using sum_val_bind_nonneg (fun b => cond b 1 (-1)) t (cond · l k) (by simpa using h) ψ

public theorem val_bind_congr {t : Comp world α} {k l : α → Comp world ℝ}
    (h : ∀ es a, t.Path es a → ∀ n (ψ : Ket n), (k a).val ψ = (l a).val ψ) (ψ : Ket n) :
    val (t.bind k) ψ = val (t.bind l) ψ :=
  le_antisymm (val_bind_mono (fun _ _ p _ _ => (h _ _ p _ _).le) ψ)
    (val_bind_mono (fun _ _ p _ _ => (h _ _ p _ _).ge) ψ)

/-- Linearity in the continuation. -/
public theorem val_bind_sum {ι : Type} [Fintype ι] (c : ι → ℝ) (t : Comp world α) {k : ι → α → Comp world ℝ}
    {l : α → Comp world ℝ} (h : ∀ a n (ψ : Ket n), (l a).val ψ = ∑ i, c i * (k i a).val ψ) (ψ : Ket n) :
    val (t.bind l) ψ = ∑ i, c i * val (t.bind (k i)) ψ := by
  have key (s : ℝ) := sum_val_bind_nonneg (fun i : Option ι => s * i.elim (-1) c) t (·.elim l k)
    (fun _ a _ n ψ => by simp [Fintype.sum_option, h, mul_assoc, Finset.mul_sum]) ψ
  have h₁ := key 1; have h₂ := key (-1)
  simp [Fintype.sum_option] at h₁ h₂
  linarith

public theorem val_map_mono {t : Comp world α} {f g : α → ℝ} (h : ∀ es a, t.Path es a → f a ≤ g a) (ψ : Ket n) :
    val (t.map f) ψ ≤ val (t.map g) ψ := by
  simpa using val_bind_mono (k := fun a => .done (f a)) (l := fun a => .done (g a))
    (fun _ _ p _ ψ => mul_le_mul_of_nonneg_right (h _ _ p) (nsq_nonneg ψ)) ψ

public theorem val_map_sum {ι : Type} [Fintype ι] (c : ι → ℝ) (t : Comp world α) (f : ι → α → ℝ) (ψ : Ket n) :
    val (t.map fun a => ∑ i, c i * f i a) ψ = ∑ i, c i * val (t.map (f i)) ψ := by
  simpa using val_bind_sum c t (k := fun i a => .done (f i a)) (l := fun a => .done (∑ i, c i * f i a))
    (fun _ _ _ => by simp [Finset.sum_mul, mul_assoc]) ψ

public theorem val_map_add (t : Comp world α) (f g : α → ℝ) (ψ : Ket n) :
    val (t.map fun a => f a + g a) ψ = val (t.map f) ψ + val (t.map g) ψ := by
  simpa using val_map_sum (fun _ => 1) t (cond · f g) ψ

public theorem val_map_const_mul (t : Comp world α) (c : ℝ) (f : α → ℝ) (ψ : Ket n) :
    val (t.map fun a => c * f a) ψ = c * val (t.map f) ψ := by
  simpa using val_map_sum (fun _ : Unit => c) t (fun _ => f) ψ

@[simp] public theorem val_map_zero (t : Comp world α) (ψ : Ket n) : val (t.map fun _ => 0) ψ = 0 := by
  simpa using val_map_const_mul t 0 (fun _ => 0) ψ

public theorem val_map_nonneg {t : Comp world α} {f : α → ℝ} (h : ∀ es a, t.Path es a → 0 ≤ f a) (ψ : Ket n) :
    0 ≤ val (t.map f) ψ :=
  (val_map_zero t ψ).ge.trans (val_map_mono h ψ)

/-! ## The probability of returning -/

/-- An effect that is answered keeps the norm. -/
theorem val_ask_one {e : Eff BitDist BitFun} (ne : e ≠ .abort) (q : world.effects.In e) (ψ : Ket n) :
    val (.ask e q fun _ => .done 1) ψ = nsq ψ := by
  cases e <;> simp only [val, one_mul, Ex_const, nsq_onWires_gate, nsq_measP_sum, nsq_extendK_mulVec]
  case qcall => exact nsq_mulVec_of_isometry _ (onWires_unitary (oracleU_unitary _) _) ψ
  case free => exact nsq_traceK_sum (Nat.sub_le ..) ψ
  case abort => exact (ne rfl).elim

/-- A computation returns with probability at most one … -/
public theorem val_one_le (t : Comp world α) (ψ : Ket n) : val (t.map fun _ => 1) ψ ≤ nsq ψ := by
  induction t generalizing n with
  | done => simp
  | ask e q k ih =>
    obtain rfl | ne := eq_or_ne e .abort
    exacts [nsq_nonneg ψ, (val_ask_mono (by simpa using fun r => ih r) ψ).trans_eq (val_ask_one ne q ψ)]

/-- … and with probability one if every path ends. -/
public theorem val_one {t : Comp world α} (h : t.Total) (ψ : Ket n) : val (t.map fun _ => 1) ψ = nsq ψ := by
  refine (val_one_le t ψ).antisymm ?_
  induction t generalizing n with
  | done => simp
  | ask e q k ih =>
    exact (val_ask_one (by rintro rfl; exact not_all_abort _ h) q ψ).ge.trans
      (val_ask_mono (by simpa using fun r => ih r (h.next r)) ψ)

public theorem val_map_le {t : Comp world α} {f : α → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ es a, t.Path es a → f a ≤ c)
    (ψ : Ket n) : val (t.map f) ψ ≤ c * nsq ψ :=
  calc _ ≤ val (t.map fun _ => c * 1) ψ := val_map_mono (by simpa using h) ψ
    _ ≤ _ := by rw [val_map_const_mul]; exact mul_le_mul_of_nonneg_left (val_one_le t ψ) hc

/-- An effect keeps an inequality up to a multiple of the squared norm. -/
public theorem val_ask_le_add {e : Eff BitDist BitFun} {q : world.effects.In e}
    {k l : world.effects.Out e → Comp world ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ r (ψ : Ket (topAfter n e q)), (k r).val ψ ≤ (l r).val ψ + c * nsq ψ) (ψ : Ket n) :
    val (.ask e q k) ψ ≤ val (.ask e q l) ψ + c * nsq ψ := by
  have sum := sum_val_ask_nonneg ![-1, 1, 1] e q ![k, l, fun _ => .done c]
    (fun r ψ => by simpa [Fin.sum_univ_three, add_assoc] using! h r ψ) ψ
  have slack : val (.ask e q fun _ => .done c) ψ ≤ c * nsq ψ := val_map_le (t := perform e q) hc (fun _ _ _ => le_rfl) ψ
  simp [Fin.sum_univ_three] at sum
  linarith

/-! ## Sampling and applying functions -/

section Sample
variable [Fintype α] [Nonempty α]

/-- An injective code of a finite type. -/
@[expose] public noncomputable def code (a : α) : BitVec (Fintype.card α) := .ofNat _ (Fintype.equivFin α a)

omit [Nonempty α] in
public theorem code_injective : Function.Injective (code : α → _) := fun a b e => by
  have lt (a : α) := (Fintype.equivFin α a).isLt.trans Nat.lt_two_pow_self
  have := congrArg BitVec.toNat e
  simp only [code, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt _)] at this
  exact (Fintype.equivFin α).injective (Fin.ext this)

/-- A draw from `μ`. -/
@[expose] public noncomputable def sample (μ : Distribution α) : Comp world α :=
  .ask (.call ⟨μ.map code⟩) 0#0 fun x => .done (Function.invFun code x)

@[simp] public theorem val_sample (μ : Distribution α) (k : α → Comp world ℝ) (ψ : Ket n) :
    val ((sample μ).bind k) ψ = Ex μ fun a => val (k a) ψ := by
  simp only [sample, ask_bind, done_bind, val, Ex_map, Function.leftInverse_invFun code_injective _]

@[simp] public theorem classical_sample (μ : Distribution α) : (sample μ).Classical := fun _ => trivial

@[simp] public theorem rename_sample (ρ : ℕ → ℕ) (μ : Distribution α) : rename ρ (sample μ) = sample μ := rfl

@[simp] public theorem all_sample {μ : Distribution α} {Φ : α → Prop} : ((sample μ).All fun _ => Φ) ↔ ∀ a, Φ a :=
  ⟨fun h a => Function.leftInverse_invFun code_injective a ▸ (h.next (code a)).result,
    fun h => .ask ⟨0⟩ fun _ => .done (h _)⟩

end Sample

/-- A computation that does not touch qubits sees the state only through what follows it. -/
public theorem Classical.val_bind {t : Comp world α} (h : t.Classical) (k : α → Comp world ℝ) (ψ : Ket n) :
    val (t.bind k) ψ = val (t.map fun a => val (k a) ψ) (Ket.zero 0) := by
  induction t with
  | done => simp [nsq_pi_single]
  | ask e q _ ih => cases e <;> simp_all [Classical, val]

/-- It commutes with every computation. -/
public theorem Classical.val_comm {s : Comp world α} (h : s.Classical) (t : Comp world β) (k : α → β → Comp world ℝ)
    (ψ : Ket n) : val (s.bind fun a => t.bind (k a)) ψ = val (t.bind fun b => s.bind (k · b)) ψ := by
  induction s with
  | done => rfl
  | ask e q _ ih =>
    cases e <;> try exact h.elim
    case call => simp only [ask_bind, val, fun x => ih x (h x)]; exact (val_bind_sum _ t (fun _ _ _ => rfl) ψ).symm
    case idle => exact (ih () h).trans (val_bind_congr (by intros; rfl) ψ)
    case abort => exact ((val_bind_sum (ι := Empty) nofun t (k := nofun) (by intros; rfl) ψ).trans (by simp)).symm

/-- `|x⟩|y⟩ ↦ |x⟩|y ⊕ f x⟩` on the qubits `0, …, a + b - 1`. -/
public abbrev query {a b : ℕ} (f : BitVec a → BitVec b) : Comp world Unit := perform (.qcall ⟨f⟩) Fin.val

public theorem scoped_query {a b : ℕ} (f : BitVec a → BitVec b) : Scoped (a + b) (query f) :=
  ⟨fun j => j.isLt, Fin.val_injective, rfl⟩

end Comp

end Crypto
