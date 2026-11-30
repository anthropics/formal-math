/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Levels.Alg
public import QL.P03.Reductions
public import QL.P02.Lwe.Solver
import QL.P02.LweCircuit
import QL.Prob.Test.Solvers
import QL.P03.Invert.Methods
import QL.Num.Logs.Basic

/-! # Paper 3, Part 2: solvers and distinguishers for LWE as boxes, and algorithms that call them -/

public section

namespace QL.P03

/-! ## The parameters of Theorem 16.3 -/

section

open P02 Real

/-- The exponent in the bound for the number of coherent calls in Theorem 16.3. -/
@[expose] def eLv : ℕ := 60

/-- A basis of a rank between `1` and `n̄` and a positive number. -/
@[expose] def TransQ.UpTo (nb : ℕ) (x : TransQ) : Prop := 1 ≤ x.1 ∧ x.1 ≤ nb ∧ Common.HasIndependentColumns x.2.1 ∧
  0 < x.2.2

theorem TransQ.upTo_of_inst {g g' : ℝ} {A H : EReal} {nb : ℕ} {x : TransQ}
    (h : (TransferUpTo g g' A H nb).IsInstance x) :
    x.UpTo nb :=
  have ⟨⟨pos, le⟩, basis, level, _⟩ := h
  ⟨pos, le, basis, level⟩

end

/-! ## The parameters of Theorem B -/

open QL.Common Real

attribute [fields] P03.encLweArgs

noncomputable instance : TestMeans := ⟨fun _ => inferInstance, P02.cosLast, P02.changeCos_cosLast⟩

/-- The parameters of LWE and a rank. -/
structure LweAt : Type where
  a : LweArgs
  n : ℕ

@[fields] instance : Enc LweAt :=
  ⟨fun z => enc (UnaryNumber.mk z.a.k, UnaryNumber.mk z.a.p, UnaryNumber.mk z.a.m, UnaryNumber.mk ⌈1 / z.a.δ⌉₊,
    UnaryNumber.mk z.n, z.a)⟩

/-- The parameters in the range `r`. -/
abbrev Dom (r : LweArgs → ℕ → Prop) : Type := {z : LweAt // r z.a z.n}

namespace LweArgs

variable (a : LweArgs) {x y : ℕ}

/-- The box is a `δ`-distinguisher without advice. -/
@[expose] def Tells (β : HBox x y) : Prop :=
  β.Plain ∧ ∃ _ : NeZero a.q, a.δ ≤ |(β.test _).signedAdvantage (lweTorus a.k a.m a.q a.p a.α) (uniformLaw _)|

/-- The box is a `δ`-solver without advice. -/
@[expose] def Finds (β : HBox x y) : Prop :=
  β.Plain ∧ ∃ _ : NeZero a.q, a.δ ≤ (β.orc _ _).finds (uniformLaw _) (lweTorusAt (k := a.k) a.m a.q a.p a.α)

/-- The box is a solver or a distinguisher, as `a` says. -/
@[expose] def By (β : HBox x y) : Prop := bif a.solver then a.Finds β else a.Tells β

private theorem extra_eq : a.extra = P02.solverCount a.δ := rfl

/-- `(n m ⌈1/δ⌉)^e` -/
@[expose] def count (n e : ℕ) : ℕ := (n * a.m * ⌈1 / a.δ⌉₊) ^ e

/-- `ℓ_q`, if `q` is a power of two. -/
@[expose] def lq : ℕ := Nat.log 2 a.q

/-- `q = 2^(ℓ_q)` and `n̄ < k ℓ_q`. -/
@[expose] def Pow (nb : ℕ) : Prop := a.q = 2 ^ a.lq ∧ nb < a.k * a.lq

/-- The task that the algorithm `ℛ` solves, in the notation of Theorem 16.3. -/
noncomputable abbrev task (n : ℕ) (A H : ℝ) : Search TransQ TransA :=
  TransferUpTo (cLv * n * √(a.ell n) / a.α) (cLv * √(n * a.ell n)) A H n

theorem ell_lv (n : ℕ) : (a.lv n).ell = a.ell n := by simp [Lv.ell, ell]

variable {a} {n e : ℕ} {G : Type} [Gates G] [Gates.Matrices G]

theorem Broken.wf {V : QuantumCircuit G} (h : a.Broken V) : V.WellFormed := h.2.1

theorem Broken.by [Gates.Lawful G] {V : QuantumCircuit G} (h : a.Broken V) (E : HEnv := .trivial) :
    a.By (V.box h.wf V.blank E) := by
  unfold By Finds Tells
  rw [QuantumCircuit.orc_box, QuantumCircuit.test_box]
  have plain : (V.box h.wf V.blank E).Plain := QuantumCircuit.plain_box h.wf E
  obtain ⟨_, -, wins⟩ := id h
  revert wins
  generalize V.box h.wf V.blank E = β at plain ⊢
  cases a.solver <;> exact fun wins => ⟨plain, _, wins⟩

/-- A circuit that reads no input of LWE neither solves nor distinguishes. -/
private theorem Broken.exists_size_le {V : QuantumCircuit G} (h : a.Broken V) (hδ : 0 < a.δ) :
    ∃ (_ : NeZero a.q) (x : P02.Query a.k a.m a.q a.p), bitSize x ≤ V.inputQubits := by
  obtain ⟨_, -, wins⟩ := h
  refine ⟨inferInstance, ?_⟩
  by_contra! long
  have δ0 : (0 : ℝ) < a.δ := mod_cast hδ
  cases e : a.solver <;> simp only [e, Bool.cond_true, Bool.cond_false] at wins
  · have silent : (V.decider : RandomFunction (P02.Query a.k a.m a.q a.p) _) = fun _ => .pure none :=
      funext fun x => ite_eq_right (long x).not_ge
    simp [silent, RandomFunction.signedAdvantage, RandomFunction.accepts, PMF.bind_const, δ0.not_ge] at wins
  · have silent : (V.solver : RandomFunction (P02.Query a.k a.m a.q a.p) fun _ => Fin a.k → ZMod a.q) = fun _ =>
        .pure none :=
      funext fun x => ite_eq_right (long x).not_ge
    simp only [silent, RandomFunction.finds, PMF.pr_bind, PMF.pr_map, PMF.bind_const] at wins
    simp [PMF.real, δ0.not_ge] at wins

namespace Valid

variable (h : a.Valid)
include h

theorem one_le_k : 1 ≤ a.k := h.1

@[sign] theorem one_le_m : 1 ≤ a.m := h.2.1

theorem two_le_q : 2 ≤ a.q := h.2.2.1

theorem neZero : NeZero a.q := ⟨(two_pos.trans_le h.two_le_q).ne'⟩

@[sign] theorem δ_pos : 0 < a.δ := have ⟨_, _, _, _, _, pos, _⟩ := h; pos

theorem δ_le : a.δ ≤ 1 := have ⟨_, _, _, _, _, _, le⟩ := h; le

theorem one_le_div : (1 : ℝ) ≤ a.m / a.δ := by logs [h.δ_le]

theorem tester : a.tester.Valid := by
  obtain ⟨k1, m1, q2, α0, α1, δ0, δ1⟩ := h
  refine ⟨k1, m1.trans (Nat.le_add_right ..), q2, α0, α1, ?_, ?_⟩ <;> simp only [LweArgs.tester]
  · positivity
  · linarith

theorem one_le_ceil : 1 ≤ ⌈1 / a.δ⌉₊ := Nat.ceil_pos.2 (one_div_pos.2 h.δ_pos)

theorem ceil_le : (⌈1 / a.δ⌉₊ : ℚ) ≤ 2 / a.δ := by logs [h.δ_le]

private theorem ceil_le_two_mul {c : ℚ} (hc : c ≤ 2) : ⌈c / a.δ⌉₊ ≤ 2 * ⌈1 / a.δ⌉₊ := Nat.ceil_le.2 (by logs)

private theorem ceil_tester_le : ⌈1 / a.tester.δ⌉₊ ≤ 2 * ⌈1 / a.δ⌉₊ := by
  rw [LweArgs.tester, one_div, mul_inv, ← div_eq_mul_inv]
  exact h.ceil_le_two_mul (by norm_num)

private theorem m_tester_le : a.tester.m ≤ 2 ^ 17 * a.m * ⌈1 / a.δ⌉₊ := by
  have lg : Nat.size ⌈2 / a.δ⌉₊ ≤ 2 * ⌈1 / a.δ⌉₊ :=
    (Nat.size_le.2 Nat.lt_two_pow_self).trans (h.ceil_le_two_mul le_rfl)
  calc a.tester.m ≤ a.m + 2 * P02.solverC * (2 * ⌈1 / a.δ⌉₊) := by
        simpa [LweArgs.tester, extra_eq] using (P02.solverCount_le h.δ_pos h.δ_le).trans (Nat.mul_le_mul_left _ lg)
    _ ≤ _ := by logs [h.one_le_ceil, P02.solverC]

variable (hn : 2 ≤ n)
include hn

theorem two_le : (2 : ℝ) ≤ n * a.m / a.δ := by logs [h.δ_le]

theorem log_two_le_ell : log 2 ≤ a.ell n := log_le_log two_pos (h.two_le hn)

theorem log_le_ell : log n ≤ a.ell n := by logs [h.δ_le, ell]

theorem one_le_bigQ {C : ℝ} (hC : 1 ≤ C) : 1 ≤ a.bigQ C n := by
  logs [h.log_two_le_ell hn, bigQ, 1 / 2 ≤ log n, 1 / 2 ≤ a.ell n]

theorem two_le_base : 2 ≤ n * a.m * ⌈1 / a.δ⌉₊ := by logs [h.one_le_ceil]

theorem ell_tester : a.ell n ≤ a.tester.ell n ∧ a.tester.ell n ≤ 20 * a.ell n := by
  have δ_eq : a.tester.δ = 4 / 5 * a.δ := rfl
  have le_m : a.m ≤ a.tester.m := Nat.le_add_right ..
  rw [ell, ell, δ_eq]
  logs [h.two_le hn, h.ceil_le, h.m_tester_le]

theorem count_tester : a.tester.count n e ≤ a.count n (20 * e) := by
  rw [count, count, pow_mul]
  gcongr
  logs [h.two_le_base hn, h.m_tester_le, h.ceil_tester_le]

theorem count_le {C : ℕ} (hC : 2 * e ≤ C) : a.count n e ≤ (n * a.m / a.δ : ℝ) ^ C := by
  logs [h.two_le hn, h.ceil_le, count, (n * a.m * ⌈1 / a.δ⌉₊ : ℝ) ≤ (n * a.m / a.δ) ^ 2]

end Valid

/-- The length of the input of the circuit bounds `k`, `m`, `lg q` and the number of digits. -/
theorem Broken.le {V : QuantumCircuit G} (h : a.Broken V) (ha : a.Valid) :
    a.k ≤ V.inputQubits ∧ a.m ≤ V.inputQubits ∧ a.q.size ≤ V.inputQubits ∧ a.p ≤ V.inputQubits := by
  obtain ⟨_, ⟨A, b⟩, fits⟩ := h.exists_size_le ha.δ_pos
  let i : Fin a.m := ⟨0, ha.one_le_m⟩
  let j : Fin a.k := ⟨0, ha.one_le_k⟩
  have whole : leafCount A.row + leafCount b ≤ V.inputQubits := by
    have ser := (enc (A, b)).length_prefixCode
    rw [bitSize, bitsOf_eq] at fits
    change (enc (A, b)).size ≤ _
    omega
  have row : leafCount (A.row i) ≤ leafCount A.row := leafCount_apply_le A.row i
  have modulus : a.q.size < leafCount (A.row i) :=
    ((size_lt_leafCount a.q).trans (leafCount_lt_leafCount_zmod (A.row i j))).trans_le (leafCount_apply_le _ j)
  have digits : (2 ^ a.p).size < leafCount b :=
    ((size_lt_leafCount _).trans (leafCount_lt_leafCount_zmod (b i))).trans_le (leafCount_apply_le b i)
  have dim : a.k ≤ leafCount (A.row i) := dim_le_leafCount (A.row i)
  have samples : a.m ≤ leafCount b := dim_le_leafCount b
  rw [Nat.size_pow] at digits
  omega

theorem InRange.mono {ξ ξ' C : ℝ} (h : a.InRange ξ C n) (hξ : 1 ≤ ξ) (le : ξ ≤ ξ') : a.InRange ξ' C n := by
  obtain ⟨valid, hn, l, modulus, noise, rank⟩ := h
  refine ⟨valid, hn, l, modulus, noise, rank.trans (mul_le_mul_of_nonneg_right le ?_)⟩
  exact nonneg_of_mul_nonneg_right ((Nat.cast_nonneg n).trans rank) (by linarith)

end LweArgs

theorem size_lweIn_le {k m q p : ℕ} [NeZero q] (x : P02.Query k m q p) :
    bitSize x ≤ 100 * (m + k + q.size + p + 1) ^ 3 := by
  obtain ⟨s, hs⟩ : ∃ s, s = m + k + q.size + p + 1 := ⟨_, rfl⟩
  have modulus := leafCount_nat_le q
  have digits := leafCount_nat_le_of_le (le_refl (2 ^ p))
  have one : 1 ≤ s * s := Nat.mul_pos (by omega) (by omega)
  have index {r : ℕ} (hr : r ≤ s) : leafCount (Enumeration.list : List (Fin r)) ≤ 4 * (s * s) := by
    have list : leafCount (Enumeration.list : List (Fin r)) ≤ _ := leafCount_finRange_le r
    have square : r * r ≤ s * s := Nat.mul_le_mul hr hr
    omega
  have row (i) : leafCount (x.1.row i) ≤ 4 * (s * s) + s * (6 * s) := by
    grw [leafCount_fun_le (x.1.row i) fun _ => leafCount_zmod_le _, index (by omega), Enumeration.card_fin]
    gcongr <;> omega
  have matrix : leafCount x.1.row ≤ 4 * (s * s) + s * (4 * (s * s) + s * (6 * s)) := by
    grw [leafCount_fun_le x.1.row row, index (by omega), Enumeration.card_fin, show m ≤ s by omega]
  have vector : leafCount x.2 ≤ 4 * (s * s) + s * (11 * s) := by
    grw [leafCount_fun_le x.2 fun _ => leafCount_zmod_le _, index (by omega), Enumeration.card_fin]
    gcongr <;> omega
  have ser := (enc x).length_prefixCode
  have parts : (enc x).size = leafCount x.1.row + leafCount x.2 := rfl
  have cube : s * s ≤ s * s * s := Nat.le_mul_of_pos_right _ (by omega)
  rw [bitSize, bitsOf_eq, ← hs]
  nlinarith

/-! ## The parameters are computed -/

section
variable {Γ : Ctx} {z : Γ.ι → LweAt} (h : Poly Γ z)
include h

theorem poly_at_k : PolyU Γ fun i => (z i).a.k := PolyT.hd h

theorem poly_at_p : PolyU Γ fun i => (z i).a.p := by poly

theorem poly_at_m : PolyU Γ fun i => (z i).a.m := by poly

theorem poly_at_inv : PolyU Γ fun i => ⌈1 / (z i).a.δ⌉₊ := by poly

theorem poly_at_args :
    Poly Γ fun i => ((z i).a.k, (z i).a.m, (z i).a.q, (z i).a.p, (z i).a.α, (z i).a.δ, (z i).a.solver) :=
  (LweAt.poly_a h).of_enc fun _ => rfl

theorem poly_at_count (e : ℕ) : PolyU Γ fun i => (z i).a.count (z i).n e := by
  poly [LweArgs.count, poly_at_m h, poly_at_inv h]

end

theorem poly_at_mk {Γ : Ctx} {k m q p n : Γ.ι → ℕ} {α δ : Γ.ι → ℚ} {s : Γ.ι → Bool} (hk : PolyU Γ k) (hm : PolyU Γ m)
    (hq : Poly Γ q) (hp : PolyU Γ p) (hα : Poly Γ α) (hδ : Poly Γ δ) (hδ' : PolyU Γ fun i => ⌈1 / δ i⌉₊) (hs : Poly Γ s)
    (hn : PolyU Γ n) : Poly Γ fun i => LweAt.mk ⟨k i, m i, q i, p i, α i, δ i, s i⟩ (n i) :=
  LweAt.poly_of hk hp hm hδ' hn (LweArgs.poly_of hk.toPoly hm.toPoly hq hp.toPoly hα hδ hs)

theorem poly_at_of {Γ : Ctx} {a : Γ.ι → LweArgs} {n x : Γ.ι → ℕ} (ha : Poly Γ a) (hn : PolyU Γ n)
    (u : PBd Γ fun i => (a i).scale (n i)) (v : PBd Γ x)
    (le : ∀ i, (a i).k ≤ x i ∧ (a i).m ≤ x i ∧ (a i).q.size ≤ x i ∧ (a i).p ≤ x i) :
    Poly Γ fun i => LweAt.mk (a i) (n i) := by
  choose k_le m_le _ p_le using le
  have hk : PolyU Γ fun i => (a i).k := .of_bd (by poly) (v.of_le k_le)
  have hp : PolyU Γ fun i => (a i).p := .of_bd (by poly) (v.of_le p_le)
  have hm : PolyU Γ fun i => (a i).m := .of_bd (by poly) (v.of_le m_le)
  have inv : PolyU Γ fun i => ⌈1 / (a i).δ⌉₊ := .of_bd (by poly) (u.of_le fun _ => Nat.le_add_left ..)
  exact LweAt.poly_of hk hp hm inv hn ha

theorem poly_tester {Γ : Ctx} {z : Γ.ι → LweAt} (h : Poly Γ z) (valid : ∀ i, (z i).a.Valid) :
    Poly Γ fun i => LweAt.mk (z i).a.tester (z i).n := by
  have inv : PBd Γ fun i => ⌈1 / (z i).a.tester.δ⌉₊ :=
    ((PBd.const 2).mul (poly_at_inv h).bd).of_le fun i => (valid i).ceil_tester_le
  have count := P02.polyU_solverCount (by poly) fun i => ⟨(valid i).δ_pos, (valid i).δ_le⟩
  have samples := (poly_at_m h).un_add count
  exact poly_at_mk (poly_at_k h) samples (by poly) (P02.polyU_digitsOf _ samples (by poly) (poly_at_p h)) (by poly)
    (by poly) (.of_bd (by poly) inv) (.const _) (LweAt.polyU_n h)

/-- The numbers for the distinguisher; the number of samples is formed once. -/
theorem poly_testerArgs {Γ : Ctx} {z : Γ.ι → LweAt} (h : Poly Γ z) (valid : ∀ i, (z i).a.Valid) :
    Poly Γ fun i => (z i).a.tester := by
  have count := P02.polyU_solverCount (by poly) fun i => ⟨(valid i).δ_pos, (valid i).δ_le⟩
  have ha := LweAt.poly_a h
  refine Poly.share ((poly_at_m h).un_add count) ?_
  keep samples
  have hk := LweArgs.poly_k ha
  have hq := LweArgs.poly_q ha
  have hα := LweArgs.poly_α ha
  have hδ := (Poly.const (4 / 5 : ℚ)).rat_mul (LweArgs.poly_δ ha)
  have digits := P02.polyU_digitsOf (10 ^ 6) samples hα (poly_at_p h)
  exact LweArgs.poly_of hk (PolyU.toPoly samples) hq digits.toPoly hα hδ (.const false)

/-- The parameters with the distinguisher, from its recorded numbers. -/
theorem poly_tester_of {Γ : Ctx} {z : Γ.ι → LweAt} (h : Poly Γ z) (valid : ∀ i, (z i).a.Valid)
    (held : Poly Γ fun i => (z i).a.tester) : Poly Γ fun i => LweAt.mk (z i).a.tester (z i).n := by
  have sizes := poly_tester h valid
  have hk : PolyU Γ fun i => (z i).a.tester.k := poly_at_k h
  have hp : PolyU Γ fun i => (z i).a.tester.p := .of_bd (LweArgs.poly_p held) (poly_at_p sizes).bd
  have hm : PolyU Γ fun i => (z i).a.tester.m := .of_bd (LweArgs.poly_m held) (poly_at_m sizes).bd
  have inv : PolyU Γ fun i => ⌈1 / (z i).a.tester.δ⌉₊ :=
    .of_bd ((Poly.const 1).rat_div (LweArgs.poly_δ held)).rat_natCeil (poly_at_inv sizes).bd
  have hn : PolyU Γ fun i => (z i).n := LweAt.polyU_n h
  exact LweAt.poly_of hk hp hm inv hn held

/-- The number on which the time depends is computed from the input. -/
theorem LweArgs.poly_scale {Γ : Ctx} {a : Γ.ι → LweArgs} {n : Γ.ι → ℕ} (ha : Poly Γ a) (hn : Poly Γ n) :
    Poly Γ fun i => (a i).scale (n i) := by poly [LweArgs.scale, LweArgs.poly_m ha, LweArgs.poly_δ ha]

theorem LweArgs.Valid.one_le_scale {a : LweArgs} (h : a.Valid) (n : ℕ) : 1 ≤ a.scale n :=
  h.2.1.trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))

/-! ## Algorithms that find lattice vectors -/

theorem sivp_wins_mono {n : ℕ} {γ γ' : ℝ} (le : γ ≤ γ') (B : RatMatrix n n) (μ) :
    (SIVP n γ).wins B μ ≤ (SIVP n γ').wins B μ :=
  PMF.pr_mono _ fun _ ⟨y, e, h⟩ => ⟨y, e, P02.sivp_mono h le⟩

/-- The box solves the instances of size at most `b`, except with probability `2^(-n)`. -/
abbrev SureSolver (n : ℕ) (γ : ℝ) (b : ℕ) {x y : ℕ} (β : HBox x y) : Prop :=
  β.Plain ∧ ∀ B, HasIndependentColumns B → bitSize B ≤ b →
    1 - 2⁻¹ ^ n ≤ (SIVP n γ).wins B (β.orc _ (fun _ => Family n) B)

theorem SureSolver.mono {n b x y : ℕ} {γ γ' : ℝ} {β : HBox x y} (h : SureSolver n γ b β) (le : γ ≤ γ') :
    SureSolver n γ' b β :=
  ⟨h.1, fun B hB small => (h.2 B hB small).trans (sivp_wins_mono le ..)⟩

theorem SureSolver.emb {n b x y : ℕ} {γ : ℝ} {β β' : HBox x y} {e} (emb : HBox.Emb β β' e) (h : SureSolver n γ b β) :
    SureSolver n γ b β' :=
  ⟨emb.plain h.1, by simpa only [emb.orc] using h.2⟩

theorem LweArgs.Tells.emb {a : LweArgs} {x y : ℕ} {β β' : HBox x y} {e} (emb : HBox.Emb β β' e) (h : a.Tells β) :
    a.Tells β' := ⟨emb.plain h.1, by simpa only [emb.test] using h.2⟩

theorem LweArgs.By.emb {a : LweArgs} {x y : ℕ} {β β' : HBox x y} {e} (emb : HBox.Emb β β' e) (h : a.By β) :
    a.By β' := by
  unfold By at h ⊢
  cases e : a.solver <;> simp only [e, Bool.cond_true, Bool.cond_false] at h ⊢
  exacts [h.emb emb, ⟨emb.plain h.1, by simpa only [emb.orc] using h.2⟩]

section
variable [HMode] [Phase] [Among]

omit [HMode] [Phase] [Among] in
/-- The hypotheses of Theorem 16.3 on the parameters; `dom` is the condition on the modulus. -/
structure LvRange (dom : LweArgs → ℕ → Prop) (a : LweArgs) (n : ℕ) : Prop where
  valid : a.Valid
  large : nLv ≤ n
  mem : dom a n

omit [HMode] [Phase] [Among] in
theorem LvRange.lv {dom a n} (h : LvRange dom a n) : (a.lv n).Valid :=
  have ⟨_, m_pos, _, α_pos, α_lt, δ_pos, δ_le⟩ := h.valid
  ⟨m_pos, h.large, α_pos, α_lt, δ_pos, δ_le⟩

omit [HMode] [Phase] [Among] in
theorem LvRange.two_le {dom a n} (h : LvRange dom a n) : 2 ≤ n := le_trans (by norm_num [nLv]) h.large

/-- In the range `dom`, a distinguisher yields an algorithm as in Theorem 16.3, with the bounds `A` and
`H`; it follows the printed algorithms `T P k p₀ q`. -/
abbrev LweTransfers (dom : LweArgs → ℕ → Prop) (A H : LweArgs → ℕ → ℝ)
    (T : Lv → ℕ → ℕ → ℕ → ∀ x : TransQ, Printed (Option (TransA x))) : Prop :=
  ToAlg (fun w β => w.1.1.a.Tells β) (fun z : Dom (LvRange dom) => TransQ.UpTo z.1.n)
    (fun z => Wins (z.1.a.task z.1.n (A z.1.a z.1.n) (H z.1.a z.1.n)) fun _ => 1 / 2) (fun z => z.1.a.count z.1.n eLv)
    fun z => T (z.1.a.lv z.1.n) z.1.a.k z.1.a.p z.1.a.q

/-- In the range `r`, a box with `Hyp` yields an algorithm that follows `P` and finds vectors with `sol`, except with
probability `2^(-n)`. -/
abbrev FindsFrom {O : ℕ → Type} [∀ n, Enc (O n)] (Hyp : LweArgs → ∀ {x y}, HBox x y → Prop) (r : LweArgs → ℕ → Prop)
    (sol : LweArgs → ∀ n, RatMatrix n n → O n → Prop) (e : ℕ)
    (P : LweArgs → ∀ n, RatMatrix n n → Printed (Option (O n))) : Prop :=
  ToAlg (I := fun z : Dom r => RatMatrix z.1.n z.1.n) (O := fun z _ => O z.1.n) (fun w β => Hyp w.1.1.a β)
    (fun _ => HasIndependentColumns) (fun z => Wins ⟨HasIndependentColumns, sol z.1.a z.1.n⟩ fun _ => 1 - 2⁻¹ ^ z.1.n)
    (fun z => z.1.a.count z.1.n e) fun z => P z.1.a z.1.n

private theorem ToAlg.ite {ι : Type} [Enc ι] {I : ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i x, Enc (O i x)]
    {Hyp Hyp' : Cond ι} {inst Goal c} {P P' : ∀ i (x : I i), Printed (Option (O i x))} (h : ToAlg Hyp inst Goal c P)
    (h' : ToAlg Hyp' inst Goal c P') {R : ι → Bool} (hR : Poly (.of ι) R) :
    ToAlg (fun w β => bif R w.1 then Hyp w β else Hyp' w β) inst Goal c fun i x => if R i then P i x else P' i x := by
  obtain ⟨hc, G, h, reached⟩ := h
  obtain ⟨-, G', h', reached'⟩ := h'
  refine ⟨hc, fun z β μ => bif R z.1.1 then G z β μ else G' z β μ,
    .cases (hR.le (.call (red_par (I := I)).param)).eq_true ?_ ?_, fun w β W env hβ hW => ?_⟩
  · exact ((h.le Ctx.Le.refl.sub).imp fun z _ _ good => by simpa [z.2] using good).text
      fun z _ _ _ printed => by simpa only [show R z.1.1.1 = true from z.2, ite_true] using printed
  · exact ((h'.le Ctx.Le.refl.sub).imp fun z _ _ good => by simpa [z.2] using good).text
      fun z _ _ _ printed => by simpa [show ¬R z.1.1.1 = true from z.2] using printed
  · cases e : R w.1 <;> simp only [e, Bool.cond_true, Bool.cond_false] at hβ hW
    exacts [reached' w β W env hβ hW, reached w β W env hβ hW]

/-- The distinguisher of Lemma 3.3 as a unit with one copy of the solver; its numbers are at hand. -/
theorem exists_units_tester {ι : Type} [Enc ι] {z : ι → LweAt} (hz : Poly (.of ι) z)
    (valid : ∀ i, (z i).a.Valid) (held : Poly (.of ι) fun i => LweAt.mk (z i).a.tester (z i).n) :
    ∃ a' U, Units (fun w β => (z w.1).a.Finds β)
      (fun w β => (z w.1).a.tester.Tells β) (fun _ => 1) a' (fun _ => 1) (fun i => (z i).a.testerOf) U := by
  have ne (w : Par ι) : NeZero (z w.1).a.q := ⟨Nat.ne_zero_of_lt (valid _).two_le_q⟩
  replace hz : Poly (ParCtx ι) fun w => z w.1 := hz.le par_le
  have ha : Poly (ParCtx ι) fun w => (z w.1).a := LweAt.poly_a hz
  replace held : Poly (ParCtx ι) fun w => LweAt.mk (z w.1).a.tester (z w.1).n := held.le par_le
  have count : PolyU (ParCtx ι) fun w => P02.solverCount (z w.1).a.δ :=
    ((poly_at_m held).un_sub (poly_at_m hz)).congr fun _ => congrArg UnaryNumber.mk (Nat.add_sub_cancel_left ..)
  obtain ⟨a', U, hU, builds, spec⟩ := P02.exists_solver_unit
    (N := fun w : Par ι => P02.solverCount (z w.1).a.δ) ok_par par_ins par_outs (poly_at_k hz)
    (poly_at_m hz) count (LweArgs.poly_q ha) (poly_at_p hz) (poly_at_p held) (LweArgs.poly_α ha)
  refine ⟨a', U, hU.len, .const _, hU.poly, hU.cost, .const _, hU.wf, hU.calls, ?_, fun w 𝓑 ready => ?_⟩
  rotate_left
  · obtain ⟨𝓣, e, carries, built⟩ := builds w 𝓑 ready.any
    exact ⟨𝓣, e, carries, P02.solverCount_mem (valid _).δ_pos (valid _).δ_le, built⟩
  rintro w β - ⟨plain, _, finds⟩
  obtain ⟨-, -, -, α0, α1, δ0, δ1⟩ := valid w.1
  have runs := (P02.solverCount_mem δ0 δ1).1
  have digits : 10 ^ 6 / (z w.1).a.α ≤ 2 ^ (z w.1).a.tester.p := P02.le_digitsOf α0 (mod_cast δ0) (mod_cast δ1) runs
  have tells := spec w (hU.wf _) β _ α0 α1 (mod_cast δ0) (mod_cast δ1) runs (le_max_left ..) digits finds
  refine ⟨HUnit.plain_box _ plain, ne w, le_trans (le_of_eq ?_) tells⟩
  simp only [LweArgs.tester]
  push_cast
  norm_num

omit [HMode] [Phase] [Among] in
private theorem wins_of_le {n : ℕ} {s s' : RatMatrix n n → Family n → Prop} (le : s ≤ s') {p}
    {W W' : RandomFunction (RatMatrix n n) fun _ => Family n} (h : Wins ⟨HasIndependentColumns, s⟩ p W)
    (e : ∀ x, HasIndependentColumns x → W' x = W x) :
    Wins ⟨HasIndependentColumns, s'⟩ p W' :=
  fun x hx => e x hx ▸ (h x hx).trans (PMF.pr_mono _ fun _ ⟨y, hy, sol⟩ => ⟨y, hy, le x y sol⟩)

/-- «By Lemma 3.3 we may assume that a distinguisher is given». -/
theorem FindsFrom.exists_by [Alphabet] [Alphabet.Built] {r r₀ : LweArgs → ℕ → Prop} {sol sol₀ e P}
    (h : FindsFrom (O := Family) LweArgs.Tells r₀ sol₀ e P)
    (valid : ∀ a n, r a n → a.Valid ∧ 2 ≤ n) (same : ∀ a n, r a n → r₀ a n ∧ sol₀ a n ≤ sol a n)
    (test : ∀ a n, r a n → r₀ a.tester n ∧ sol₀ a.tester n ≤ sol a n) :
    FindsFrom LweArgs.By r sol (20 * e + 1) fun a n B => a.byTester (P · n B) := by
  choose valid two using valid
  choose same_mem same_le using same
  choose test_mem test_le using test
  have hz : Poly (.of (Dom r)) fun z => z.1 := Poly.self.val
  have pos (z : Dom r) : 1 ≤ z.1.n * z.1.a.m * ⌈1 / z.1.a.δ⌉₊ :=
    one_le_two.trans ((valid _ _ z.2).two_le_base (two _ _ z.2))
  let Kept := Recorded fun z : Dom r => z.1.a.tester
  have kept : Poly (.of Kept) fun p => p.1.1.1 := hz.le Recorded.le
  have held := poly_tester_of kept (fun p => valid _ _ p.1.1.2) Recorded.read
  have onRecord := h.comp (φ := fun p : Kept => ⟨⟨p.1.1.1.a.tester, p.1.1.1.n⟩, test_mem _ _ p.1.1.2⟩)
    held (fun _ _ => id) (fun _ _ => id)
    (fun p _ _ => wins_of_le (test_le _ _ p.1.1.2)) (poly_at_count kept (20 * e))
    fun p => (valid _ _ p.1.1.2).count_tester (two _ _ p.1.1.2)
  obtain ⟨a', U, units⟩ := exists_units_tester kept (fun p => valid _ _ p.1.1.2) held
  have written := (onRecord.fillWriting [3, 3, 2] units fun _ _ _ _ => LweArgs.Tells.emb).comp (φ := id) .self
    (fun _ _ => id) (fun _ _ => id) (fun _ _ _ => wins_of_le le_rfl) (poly_at_count kept (20 * e + 1))
    fun p => Nat.mul_le_mul_left _ (pos p.1.1)
  have fromSolver : FindsFrom LweArgs.Finds r sol (20 * e + 1)
      fun a n B => stored [3, 3, 1] a.tester fun a' => (P a' n B).afterWriting [3, 3, 2] a.testerOf :=
    .stored (Q := fun z a' B => (P a' z.1.n B).afterWriting [3, 3, 2] z.1.a.testerOf) _
      (poly_testerArgs hz fun z => valid _ _ z.2) written
  have fromTest : FindsFrom LweArgs.Tells r sol (20 * e + 1) P :=
    h.comp (φ := fun z : Dom r => ⟨z.1, same_mem _ _ z.2⟩) hz (fun _ _ => id) (fun _ _ => id)
      (fun z _ _ => wins_of_le (same_le _ _ z.2)) (poly_at_count hz _) fun z => Nat.pow_le_pow_right (pos z) (by omega)
  exact fromSolver.ite fromTest (LweArgs.poly_solver (LweAt.poly_a hz))

end

variable (G : Type) [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Gates.Turned G]

/-- Parameters in the range `r`, a circuit that breaks them, and a basis. -/
private structure Attack (r : LweArgs → ℕ → Prop) : Type where
  a : LweArgs
  n : ℕ
  V : QuantumCircuit G
  B : RatMatrix n n
  mem : r a n
  broken : a.Broken V
  basis : HasIndependentColumns B

/-- The algorithm on the trusted machines. -/
theorem FindsFrom.exists_both {O : ℕ → Type} [∀ n, Enc (O n)] [∀ n, Enc.Injective (O n)]
    {r : LweArgs → ℕ → Prop} {sol e} {P : Circuits → _} {τ₀} (words : Words G τ₀)
    (h : ∀ [HMode] [Phase] [Among] [τ : Circuits] [Circuits.Built] [HSlot.Listed] [Fact HMode.allow],
      FindsFrom (O := O) LweArgs.By r sol e (P τ)) (valid : ∀ a n, r a n → a.Valid ∧ 2 ≤ n) :
    ∃ᵈ (s : MadeA) (s' : MadeM) (d : ℕ), ∀ _ : Form, ∀ C a n (V : QuantumCircuit G),
      2 * e ≤ C → r a n → a.Broken V →
      Both.Solves (.made s s' d) (a.scale n) a V ((n * a.m / a.δ) ^ C) ⟨HasIndependentColumns, sol a n⟩
        (1 - 2⁻¹ ^ n) ∧ ∀ B, HasIndependentColumns B → Both.Follows (.made s s' d) (a.scale n) (a, B) V
          (P ⟨Form.turns τ₀, Form.gates G⟩ a n B) := by
  have given :=
    Poly.given (x := fun j : Attack G r => (UnaryNumber.mk (j.a.scale j.n), (j.a, j.B), unary j.V.inputQubits,
      unary j.V.outputQubits))
  have time := PolyU.bd (given.fst.congr (a' := fun j : Attack G r => UnaryNumber.mk (j.a.scale j.n)) fun _ => rfl)
  have width : PBd _ fun j : Attack G r => j.V.inputQubits := given.snd.snd.fst.un_length.bd.of_le fun _ => by simp
  have input := given.snd.fst
  obtain ⟨s, s', d, runs⟩ := exists_obeying words h (κ := Attack G r) (u := fun j => j.a.scale j.n)
    (g := fun j => (j.a, j.B)) (V := (·.V)) (i := fun j => ⟨⟨j.a, j.n⟩, j.mem⟩) (x := (·.B)) (·.broken.wf) (·.basis)
    (Poly.mk (a := fun j : Attack G r => (⟨⟨j.a, j.n⟩, j.mem⟩ : Dom r))
      (poly_at_of input.fst input.snd.enum_of_fun.un time width fun j => j.broken.le (valid _ _ j.mem).1) input.snd)
    (fun given => LweArgs.poly_scale given.fst (PolyU.toPoly given.snd.enum_of_fun.un))
    fun j => (valid _ _ j.mem).1.one_le_scale _
  refine ⟨s, s', d, fun φ => ?_⟩
  obtain ⟨E, _, red, runs⟩ := runs φ
  refine fun C a n V hC hr hV => ⟨fun B hB => ?_, fun B hB => (runs ⟨a, n, V, B, hr, hV, hB⟩).2⟩
  obtain ⟨ha, hn⟩ := valid a n hr
  refine ((runs ⟨a, n, V, B, hr, hV, hB⟩).1 _ (ha.count_le hn hC)).mono fun μ hμ => ?_
  exact red.le_wins (w := (⟨⟨a, n⟩, hr⟩, ⟨V.inputQubits⟩, ⟨V.outputQubits⟩)) (hV.by E) hμ hB

end QL.P03
