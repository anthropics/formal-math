/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Two.Stop
public import QL.P01.LongCircuits.Sampler
public import QL.P01.Oracle.Units
public import QL.Run.Texts.RunMemory
import QL.P01.Sampler.Sizes
import QL.P01.Sieve.Group.Params
import QL.Num.Logs.Basic
public import QL.Text.Alg.Semantics.Notes
public import QL.Text.Alg.Value.Always

/-! # The hypothesis (Sampler) and its oracle, with the stored output of `𝒜₀` (Section 9.3, Lemma 9.6 (c)) -/

public section

open scoped ENNReal

namespace QL

open Alg Sieve

/-- `T(D, 1) ≤ units D`. -/
theorem IntLat.TT_le_units (D : ℕ) : IntLat.TT 0 D 1 ≤ units D := by
  obtain rfl | hD := D.eq_zero_or_pos
  · exact (show IntLat.TT 0 0 1 = 1 by simp [IntLat.TT]).trans_le (Nat.one_le_cast.2 units_pos)
  have lg_le : Real.logb 2 D ≤ D.size := by logs
  have lg_four_le : Real.logb 2 (4 * D) ≤ (D.size + 2 : ℕ) := by logs
  have size_le : D.size + 2 ≤ 2 ^ (D.size / 64 + 8) := by
    have : D.size / 64 < 2 ^ (D.size / 64) := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  have lg_lg_le : Real.logb 2 (Real.logb 2 (4 * D)) ≤ (D.size / 64 + 8 : ℕ) := by
    generalize D.size / 64 = e at size_le
    logs [0 < Real.logb 2 (4 * D)]
  have exponent : D.size * (4 * D.size + 4 * (D.size / 64 + 8)) ≤ unitsExp D := by
    have linear : 512 * D.size ≤ D.size ^ 2 + 2 ^ 16 := by zify; nlinarith [sq_nonneg ((D.size : ℤ) - 256)]
    have quotient : 64 * (D.size * (D.size / 64)) ≤ D.size ^ 2 := by nlinarith [Nat.mul_div_le D.size 64]
    have expand : D.size * (4 * D.size + 4 * (D.size / 64 + 8)) =
        4 * D.size ^ 2 + 4 * (D.size * (D.size / 64)) + 32 * D.size := by ring
    rw [unitsExp, expand]
    omega
  calc _ = (D : ℝ) ^ (4 * Real.logb 2 D + 4 * Real.logb 2 (Real.logb 2 (4 * D))) := by simp [IntLat.TT]
    _ ≤ (D : ℝ) ^ ((4 * D.size + 4 * (D.size / 64 + 8) : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (mod_cast hD)
        (by rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]; gcongr)
    _ ≤ _ := by
      rw [Real.rpow_natCast, units]
      exact_mod_cast (Nat.pow_le_pow_left D.lt_size_self.le _).trans (by
        rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos exponent)

/-- `T(D, β)` grows with the dimension and the bit length. -/
theorem IntLat.TT_mono (C : ℕ) {D D' β β' : ℕ} (dim : D ≤ D') (bits : β ≤ β') :
    IntLat.TT C D β ≤ IntLat.TT C D' β' := by
  have exponent {D : ℕ} (pos : 1 ≤ D) : 0 ≤ Real.logb 2 D ∧ 1 ≤ Real.logb 2 (4 * D) := by constructor <;> logs
  refine mul_le_mul ?_ (by gcongr) (by positivity) (by positivity)
  obtain rfl | pos := D.eq_zero_or_pos
  · obtain rfl | pos' := D'.eq_zero_or_pos
    · rfl
    · have := Real.logb_nonneg one_lt_two (exponent pos').2
      simpa using Real.one_le_rpow (mod_cast pos') (by linarith [(exponent pos').1])
  have rank : (1 : ℝ) ≤ D := mod_cast pos
  have := Real.logb_nonneg one_lt_two (exponent pos).2
  refine Real.rpow_le_rpow (by positivity) (mod_cast dim) (by linarith [(exponent pos).1]) |>.trans
    (Real.rpow_le_rpow_of_exponent_le (rank.trans (mod_cast dim)) ?_)
  gcongr
  exacts [one_lt_two, one_lt_two, one_pos.trans_le (exponent pos).2, one_lt_two]

/-- This bound for `T(D, 1)` has the form `2^(C log² D)` for `D ≥ 2`. -/
theorem units_le_rpow (D : ℕ) : (units D : ℝ) ≤ 2 ^ (10 * Real.log D ^ 2 + 32806) := by
  have digits : (D.size : ℝ) ≤ 1.45 * Real.log D + 1 := by logs
  have square : (D.size : ℝ) ^ 2 ≤ 2.4 * Real.log D ^ 2 + 9 :=
    (pow_le_pow_left₀ D.size.cast_nonneg digits 2).trans (by nlinarith [sq_nonneg (Real.log D - 5.5)])
  have exponent : (8 * unitsExp D : ℝ) ≤ 33 * D.size ^ 2 + 8 * 32768 := mod_cast (by unfold unitsExp; omega)
  rw [units, Nat.cast_pow, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [sq_nonneg (Real.log D)])

/-- PAPER. (Wald), after Definition 9.7, as the proof of Corollary 9.9 uses it: the calls of `t` are answered by `h`,
whose outputs have laws in `L`, in an expected number of at most `T` steps whatever came before. The expected number of
steps is at most `T` times the expected number of calls and rounds of `t`. -/
theorem wald_subst {S S' : Interface} {α : Type} {t : Alg S α} {h : ∀ q, Alg S' (S.Answer q)} {L : Laws S} {E : Fn S'}
    {ans : AllowedAnswers S} {T : ℝ≥0∞} (occurs : ∀ q, ∀ μ ∈ L q, ∀ a, μ a ≠ 0 → ans q a) (one_le : 1 ≤ T)
    (call : ∀ q, t.Asked ans q → ∀ f, (h q).mean E 1 f ≤ T + ⨆ μ ∈ L q, ∑' a, μ a * f a) :
    (t.subst h).mean E 1 0 ≤ T * t.mean (fun q f => 1 + ⨆ μ ∈ L q, ∑' a, μ a * f a) 1 0 := by
  simp only [mean_eq_wp] at *
  refine (wp_subst ..).trans_le (wp_le_mul (L := L) (p := 1) (Laws.good_of occurs _) (one_le.trans_eq (mul_one T).symm)
    fun q asked f => (call q asked f).trans_eq ?_)
  rw [Laws.fn, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]

/-- Long circuits, and a memory for the outputs of `𝒜₀`. -/
abbrev LongStore : Interface := runSig ⊞ memSig GramKey GramAux

/-- Quantum algorithms as in (Sampler), inside an algorithm that is stopped after `B` calls. They may depend on `B`: a
given program need not be executed for more than `B` steps. -/
structure Sampler.Pair where
  /-- `𝒜₀`, on a Gram matrix -/
  prep : (B : ℕ) → ∀ k : GramKey, Alg runSig (GramAux k)
  /-- `𝒜₁`, on a sampling instance and an output of `𝒜₀` -/
  draw : (B : ℕ) → ∀ I : SamplingInstance, GramAux I.key → Alg runSig (Fin I.D → ℤ)
  /-- `n` random bits -/
  coin : ∀ n, Alg runSig (coinSig.Answer n)
  /-- the constant `c_s` of Definition 9.5 -/
  cs : ℕ

namespace Sampler

/-- The sampling instances, of size `β`; of the instance `I` the tree `x I` is given. -/
@[expose, reducible] def instances (x : SamplingInstance → BinaryTree) : Ctx :=
  ⟨{I : SamplingInstance // I.Valid}, fun I => x I.1, fun I => leafCount I.1⟩

/-- The same with a budget `B`, in unary. -/
abbrev budgeted (x : SamplingInstance → BinaryTree) : Ctx := (instances x).ext (fun _ => UnaryNumber) ⊤

/-- Bounds that are polynomial in `β` and in `units D ≥ T(D, 1)`. -/
abbrev gauged : Ctx :=
  .two {I : SamplingInstance // I.Valid} (fun _ => .nil) (fun I => leafCount I.1) fun I => units I.1.D

/-- What is stored is an output of `𝒜₀`. -/
theorem Texts.asks_quantum {S : Interface} {s : Texts S} {ans : AllowedAnswers S} {P} {α : Type}
    {t : Alg SamplingAndCoins α} (h : ∀ k, (s.prep k).Sure ans (P k)) :
    (s.quantum t).Asks (ans.add (memAns P)) (memOk ⊤ P) :=
  .subst (ans := ⊤) (ok := ⊤) (fun _ _ _ => trivial) (fun _ _ => trivial) fun
    | .inl _, _ => (abides_memoized trivial (.of_sure (h _)) fun _ => id).asks.bind fun _ _ =>
      .step_bind (.bind (.inl fun _ _ => trivial) fun _ _ => .step)
    | .inr _, _ => .bind (fun _ o => (not_asked_tick o).elim) fun _ _ => .inl fun _ _ => trivial

namespace Pair

variable (s : Pair)

/-- The algorithms for the budget `B`. -/
abbrev texts (B : ℕ) : Texts runSig := ⟨s.prep B, s.draw B, s.coin⟩

/-- `X` is an output of `𝒜₀` on the Gram matrix `k`, for the budget `B`. -/
abbrev Prepared (B : ℕ) (k : GramKey) (X : GramAux k) : Prop := (s.prep B k).Out runLaws.ans X

/-- On the instance `I`, `𝒜₀` and `𝒜₁` have at most `T` events on average; whatever output of `𝒜₀` is stored, the
oracle is Gaussian. -/
structure Suffices (B T : ℕ) (I : SamplingInstance) : Prop where
  prep : (s.prep B I.key).events runLaws ≤ T
  draw : ∀ X, s.Prepared B I.key X → (s.draw B I X).events runLaws ≤ T
  gaussian : ∀ X, s.Prepared B I.key X → ∀ f,
    (s.draw B I X).wp (runLaws.fn 0) 0 f ≤ (gaussOn (sampAns s.cs)).fn 0 I f

/-- What the proof of Corollary 9.9 uses of (Sampler) (Sampler of Section 9.3): the expected cost of a call does not
depend on the budget `B`, once this is large enough; in every execution, the circuits have size and space
`T(D, 1) poly(β, B)`, and the steps between two of them are polynomial in `β` and `B`. -/
structure Good : Prop where
  sure : ∀ B I, I.Valid → ∀ X, s.Prepared B I.key X → (s.draw B I X).Sure runLaws.ans (sampAns s.cs I)
  mean : ∃ T, PBd gauged T ∧ ∀ I B, T I ≤ B → s.Suffices B (T I) I.1
  small : Small (budgeted fun I => enc I.key) (fun p => GramAux p.1.1.key) fun p => s.Prepared p.2.1.n p.1.1.key
  feas_prep : Feas (budgeted fun I => enc I.key) (fun _ => runLaws.ans) fun p => s.prep p.2.1.n p.1.1.key
  fits_prep : ∃ d, PBd (budgeted fun I => enc I.key) d ∧ (budgeted fun I => enc I.key).Bdd fun p q =>
    (s.prep p.2.1.n p.1.1.key).Asks runLaws.ans (Stream.Under (d p) q (IntLat.TT 0 p.1.1.D 1) (IntLat.TT 0 p.1.1.D 1))
  spaced : ∃ R, PBd (budgeted fun I => enc I.key) R ∧ ∀ p, Spaced runLaws.ans ⊤ (R p) (s.prep p.2.1.n p.1.1.key)
  timed_draw : Timed ((budgeted enc).ext (fun p => GramAux p.1.1.key) fun p => s.Prepared p.2.1.n p.1.1.key) runAll
    (fun p => s.draw p.1.2.1.n p.1.1.1 p.2.1) (fun p => IntLat.TT 0 p.1.1.1.D 1) fun p => IntLat.TT 0 p.1.1.1.D 1
  coins : Coins s.coin

/-- The outcomes that occur; what is recalled is an output of `𝒜₀`. -/
abbrev ans (B : ℕ) : AllowedAnswers LongStore := runLaws.ans.add (memAns (s.Prepared B))

/-- Born's rule; what is recalled is any output of `𝒜₀`. -/
abbrev laws (B : ℕ) : Laws LongStore := runLaws.add (.on (memAns (s.Prepared B)))

variable {α : Type} (t : Alg SamplingAndCoins α) (B : ℕ)

/-- `J` is a circuit that is executed in a single call of `t`. -/
@[expose] def InCall (J : Stream) : Prop :=
  ∃ q, t.Asked (baseAns s.cs) q ∧ ((s.texts B).answer q).Asked (s.ans B) (.inl J)

/-- The calls of `t` have an expected number of at most `T` events in each of their parts. -/
structure Cheap (T : ℕ) : Prop where
  sample : ∀ I, t.Asked (baseAns s.cs) (.inl I) → s.Suffices B T I
  coin : ∀ n, t.Asked (baseAns s.cs) (.inr n) → (s.coin n).events runAll ≤ T

/-- Bounds for every execution of a call of `t`: `R` for the rounds between two circuits, `d` for the descriptions of
the circuits, `p` for their sizes and spaces. -/
structure Bounded (R d p : ℕ) : Prop where
  prep : ∀ I, t.Asked (baseAns s.cs) (.inl I) → Spaced runLaws.ans ⊤ R (s.prep B I.key) ∧
    (s.prep B I.key).Asks runLaws.ans (Stream.Under d p 1 1)
  draw : ∀ I, t.Asked (baseAns s.cs) (.inl I) → ∀ X, s.Prepared B I.key X → (s.draw B I X).events runAll ≤ R ∧
    (s.draw B I X).Asks runLaws.ans (Stream.Under d p 1 1)
  coin : ∀ n, t.Asked (baseAns s.cs) (.inr n) → (s.coin n).events runAll ≤ R ∧
    (s.coin n).Asks runLaws.ans (Stream.Under d p 1 1)

variable {t B} {D T R d p : ℕ} {I : SamplingInstance}

/-- What holds for every sampling oracle holds of the quantum algorithm. -/
theorem sure_quantum {P : α → Prop} (h : t.Sure ⊤ P) : ((s.texts B).quantum t).Sure (s.ans B) P :=
  .subst (fun _ _ _ => trivial) h

theorem _root_.QL.runAns_of_law : ∀ q, ∀ μ ∈ runLaws q, ∀ a, μ a ≠ 0 → runLaws.ans q a := fun _ μ h _ e => ⟨μ, h, e⟩

private theorem sure_memoized : (memoized I.key (s.prep B I.key)).Sure (s.ans B) (s.Prepared B I.key) :=
  (abides_memoized (Q := ⊤) trivial (.of_sure fun _ h => h) fun _ _ => trivial).sure

theorem _root_.QL.Poly.instance_key {Γ : Ctx} {I : Γ.ι → SamplingInstance} (hI : Poly Γ I) :
    Poly Γ fun i => (I i).key := by poly [Poly.instance_b]

variable {s}

theorem asks_quantum : ((s.texts B).quantum t).Asks (s.ans B) (memOk ⊤ (s.Prepared B)) :=
  Texts.asks_quantum fun _ _ h => h

/-- Section 9.3: the sampling oracle of (Sampler) is Gaussian. -/
theorem Suffices.gaussian_stored (h : s.Suffices B T I) (f) :
    ((s.texts B).stored I).wp ((s.laws B).fn 0) 0 f ≤ (gaussOn (sampAns s.cs)).fn 0 I f := by
  refine wp_le_const (t := memoized ..) fun X out =>
    (wp_inl _).trans_le (h.gaussian X (s.sure_memoized X (out.mono ?_)) f)
  rintro (J | q) a ⟨μ, hμ, pos⟩
  exacts [⟨μ, hμ, pos⟩, hμ a pos]

/-- The description, the size and the space of a circuit in a single call obey the bounds `d` and `p`. -/
theorem Bounded.under (hd : s.Bounded t B R d p) {J} (hJ : s.InCall t B J) : J.Under d p 1 1 := by
  obtain ⟨q, asked, inCall⟩ := hJ
  suffices ((s.texts B).answer q).Asks (s.ans B) (memOk (Stream.Under _ _ 1 1) (s.Prepared B)) from this _ inCall
  obtain I | n := q
  · exact (abides_memoized trivial (.of_asks (hd.prep I asked).2) fun _ => id).asks.bind fun X out =>
      .step_bind (.bind (.inl (hd.draw I asked X (s.sure_memoized X out)).2) fun _ _ => .step)
  · exact .bind (fun _ o => (not_asked_tick o).elim) fun _ _ => .inl (hd.coin n asked).2

variable (hs : s.Good)
include hs

theorem Good.sure_stored (hI : I.Valid) : ((s.texts B).stored I).Sure (s.ans B) (sampAns s.cs I) :=
  s.sure_memoized.bind fun X hX => .step_bind ((Sure.inl (hs.sure B I hI X hX)).bind fun _ => .step)

private theorem sure_answer (h : t.Asks ⊤ (OnInstance D)) :
    ∀ q, t.Asked (baseAns s.cs) q → ((s.texts B).answer q).Sure (s.ans B) (baseAns s.cs q)
  | .inl _, o => hs.sure_stored (h.of_top _ o).1
  | .inr _, _ => fun _ _ => trivial

/-- Proof of 9.9, last sentence: between two calls only classical data are stored; every circuit belongs to a call. -/
theorem Good.asks_inCall (h : t.Asks ⊤ (OnInstance D)) :
    ((s.texts B).quantum t).Asks (s.ans B) (memOk (s.InCall t B) (s.Prepared B)) := by
  have circuits : ((s.texts B).quantum t).Asks (s.ans B) (Sum.elim (s.InCall t B) ⊤) :=
    .subst_asked (ans := baseAns s.cs) (sure_answer hs h) fun q asked => by
      rintro (J | m) inCall
      exacts [⟨q, asked, inCall⟩, trivial]
  rintro (J | m) asked
  exacts [circuits _ asked, asks_quantum _ asked]

/-- The oracle is Gaussian, whatever has been stored, and a call has at most `2 + 2 T` events on average. -/
private theorem Good.wp_answer (cheap : s.Cheap t B T) {q : SamplingAndCoins.Query} (asked : t.Asked (baseAns s.cs) q)
    (f) :
    ((s.texts B).answer q).wp ((s.laws B).fn 1) 1 f ≤ (2 + 2 * T : ℕ) + (gaussBits s.cs).fn 0 q f := by
  obtain I | n := q
  · have call := cheap.sample I asked
    have once := (accesses_once (t := s.prep B I.key) (L := runLaws) (M := .on (memAns (s.Prepared B))) (p := 1)
      (f := fun X => (s.draw B I X).inl.wp ((s.laws B).fn 1) 1 0) (fun _ => rfl) (fun _ h => h)
      (fun _ law X occurs => law _ occurs X rfl) ((congrFun (mean_eq_wp ..) _).trans_le call.prep)
      fun X hX => (wp_inl _).trans_le (call.draw X hX)).2
    have cost : ((s.texts B).stored I).wp ((s.laws B).fn 1) 1 0 ≤ 2 + T + T := by
      rwa [mean_eq_wp] at once
    refine wp_le_cost_add.trans (add_le_add (cost.trans_eq ?_) (call.gaussian_stored f))
    push_cast
    ring
  · have cost : (s.coin n).events runLaws ≤ T := (wp_mono_laws runLaws_subset le_rfl le_rfl).trans (cheap.coin n asked)
    have coin := wp_le_cost_add.trans (add_le_add cost (hs.coins.refines.wp n trivial f))
    refine wp_tick_le.trans ((add_le_add_right ((wp_inl _).trans_le coin) _).trans ?_)
    rw [← add_assoc]
    exact add_le_add_left (by exact_mod_cast (by omega)) _

/-- Proof of Corollary 9.9: the expected number of events of the quantum algorithm, by (Wald). A call adds its two
accesses to the events of `𝒜₀` and `𝒜₁`. -/
theorem Good.events_quantum (cheap : s.Cheap t B T) :
    ((s.texts B).quantum t).events (s.laws B) ≤ (2 + 2 * T : ℕ) * t.events (gaussBits s.cs) := by
  have wald := wald_subst (t := t) (h := (s.texts B).answer) (L := gaussBits s.cs) (E := (s.laws B).fn 1)
    (T := (2 + 2 * T : ℕ)) (fun | .inl _ => fun _ h => h.2 | .inr _ => fun _ _ _ _ => trivial) (mod_cast (by omega))
    fun q asked f => mean_eq_wp .. ▸ (hs.wp_answer cheap asked f).trans_eq (by rw [Laws.fn, Pi.zero_apply, zero_add])
  rwa [mean_eq_wp, mean_eq_wp] at wald

theorem Good.spaced_quantum (hd : s.Bounded t B R d p) {R'} (hR : Spaced ⊤ ⊤ R' t) (h : t.Asks ⊤ (OnInstance D)) :
    Spaced (s.ans B) ⊤ (R' * (2 + 2 * R + 1) + (2 + 2 * R)) ((s.texts B).quantum t) := by
  refine hR.of_top.subst (sure_answer hs h) ?_ ?_
  · rintro (I | n) o
    · refine .mono (.bind (R := 1 + (R + 1)) (.bind .ask ?_) fun X hX => .step_bind (.bind (R' := 0) (.inl (.of_events
        (hd.draw I o X (s.sure_memoized X hX)).1)) fun _ _ => .step)) (by omega)
      rintro (_ | X) -
      exacts [(hd.prep I o).1.inl.bind fun _ _ => Spaced.ask.bind_pure, Spaced.pure.mono (Nat.zero_le _)]
    · have coin : Spaced runLaws.ans ⊤ _ (s.coin n) := .of_events (hd.coin n o).1
      exact .mono (.bind .tick fun _ _ => .inl coin) (by omega)
  · rintro (I | n) - - a
    · rintro ⟨_, ⟨_, o, -⟩, -⟩
      exact o.2 trivial
    · obtain ⟨J, read, e, -⟩ := hs.coins.follows n
      rintro ⟨_, -, o⟩
      obtain ⟨_, ⟨_, o, -⟩, -⟩ := e ▸ out_inl.1 (show (s.coin n).inl.Out _ _ from o)
      exact o.2 trivial

variable {Γ : Ctx} {B : Γ.ι → ℕ}

theorem Good.feas_stored {I : Γ.ι → SamplingInstance} (hI : Poly Γ I) (valid : ∀ i, (I i).Valid) (hB : PolyU Γ B) :
    Feas Γ (fun i => s.ans (B i)) fun i => (s.texts (B i)).stored (I i) := by
  have hk := hI.instance_key
  have o {x} (h : Computes Γ fun i => x (I i)) : Γ.Le (instances x) fun i => ⟨I i, valid i⟩ := .of_sz h hI.leafCount
  have budget : Γ.Le (budgeted fun I => enc I.key) fun i => ⟨⟨I i, valid i⟩, ⟨B i⟩, trivial⟩ :=
    (o hk.1).cut hB fun _ => trivial
  refine .bind (.memoized (P := fun i => s.Prepared (B i)) hk (hs.feas_prep.le budget) (hs.small.le budget)) ?_
  refine .bind (.step _ .var) ?_
  refine .bind ?_ (.step _ .var)
  refine .inl ?_
  have draw : Feas (Γ.ext (fun i => GramAux (I i).key) fun i => s.Prepared (B i) (I i).key) (fun _ => runLaws.ans)
      fun p => s.draw (B p.1) (I p.1) p.2.1 :=
    hs.timed_draw.feas.le ((o hI.1).cut hB fun _ => trivial).under
  exact draw.le (Ctx.Le.refl.ext.ext.cut .var fun p => Sure.step (s.sure_memoized (I := I p.1.1) _ p.1.2.2) _ p.2.2)

variable {β : Γ.ι → Type} [∀ i, Enc (β i)] {t : ∀ i, Alg SamplingAndCoins (β i)} {D : Γ.ι → ℕ}
  (ht : Feas Γ (fun _ => baseAns s.cs) t) (h : ∀ i, (t i).Asks ⊤ (OnInstance (D i)))
include ht h

theorem Good.feas_quantum (hB : PolyU Γ B) : Feas Γ (fun i => s.ans (B i)) fun i => (s.texts (B i)).quantum (t i) := by
  refine ht.subst (.query_add (S := fun _ => sampSig) (S' := fun _ => coinSig) (ans := fun i => s.ans (B i))
    (h := fun i => (s.texts (B i)).answer) ?_ ?_) (fun i => sure_answer hs (h i)) ?_
  · exact hs.feas_stored (Γ := Γ.query (fun _ => sampSig) _) .var (fun p => ((h _).of_top _ p.2.2).1) hB.weaken
  · refine Feas.tick.bind ?_
    refine .inl ?_
    exact (hs.coins.served.call (Γ := Γ.query (fun _ => coinSig) _) (q := fun p => p.2.1)
      ⟨Computes.inp.tl, @PBd.var _ _ (fun _ => ⟨InterfaceCode.q (S := coinSig)⟩) _⟩ fun _ => trivial).feas.weaken
  · rintro i (I | n) <;> trivial

/-- The sampling instances that are asked. -/
private abbrev asking (s : Pair) (t : ∀ i, Alg SamplingAndCoins (β i)) : Ctx :=
  Γ.ext (fun _ => SamplingInstance) fun i I => (t i).Asked (baseAns s.cs) (.inl I)

omit hs h in
private theorem small_asked :
    Small Γ (fun _ => SamplingInstance) fun i I => (t i).Asked (baseAns s.cs) (.inl I) :=
  have ⟨a, ha, asks⟩ := ht.asks
  ⟨a, ha, fun i _ o => (Nat.le_add_left ..).trans (asks i _ o)⟩

omit h in
private theorem servedIn_coin : ServedIn (S := coinSig) Γ (fun i n => (t i).Asked (baseAns s.cs) (.inr n)) s.coin 1 1 :=
  have ⟨_, ha, asks⟩ := ht.asks
  hs.coins.served.servedIn_of_le (fun _ _ _ => trivial) ha fun i _ o => (Nat.le_add_left ..).trans (asks i _ o)

/-- The calls to the memory are short. -/
theorem Good.asks_memory (hB : PolyU Γ B) : ∃ m, PBd Γ m ∧ ∀ i, ((s.texts (B i)).quantum (t i)).Asks (s.ans (B i))
    fun q => (q.isRight → (InterfaceCode.q q).size ≤ m i) ∧
      ∀ k, q = .inr (.inl k) → ∀ X, s.Prepared (B i) k X → leafCount X ≤ m i := by
  have hI : Poly (asking s t) fun p => p.2.1 := .var
  have hk := hI.instance_key
  have o : (asking s t).Le (instances fun I => enc I.key) fun p => ⟨p.2.1, ((h _).of_top _ p.2.2).1⟩ :=
    .of_sz hk.1 hI.leafCount
  obtain ⟨z, hz, small⟩ := hs.small.le (o.cut hB.weaken fun _ => trivial)
  obtain ⟨m, hm, le⟩ := (((PBd.const 4).add hk.leafCount).add hz).of_ext (small_asked ht)
  refine ⟨m, hm, fun i => .subst_asked (ans := baseAns s.cs) (sure_answer hs (h i)) ?_⟩
  rintro (I | n) o
  · have := le i I o
    refine (abides_memoized ⟨fun _ => ?_, ?_⟩ (.of_asks fun _ _ => ⟨nofun, nofun⟩)
      fun X hX => ⟨fun _ => ?_, nofun⟩).asks.bind fun _ _ =>
        .step_bind (.bind (.inl fun _ _ => ⟨nofun, nofun⟩) fun _ _ => .step)
    · change 1 + 1 + (1 + leafCount I.key) ≤ _
      dsimp only at this; omega
    · rintro _ ⟨⟩ X hX
      exact (small ⟨i, I, o⟩ X hX).trans (le_of_add_le_right this)
    · have := small ⟨i, I, o⟩ X hX
      change 1 + 1 + (1 + 1 + (leafCount I.key + leafCount X)) ≤ _
      dsimp only at *; omega
  · exact .bind (fun _ o => (not_asked_tick o).elim) fun _ _ => .inl fun _ _ => ⟨nofun, nofun⟩

/-- The expected number of events of a call is polynomial in `β` and `units D`, for the largest `D` and `β`. -/
theorem Good.exists_cheap (hD : PBd Γ fun i => units (D i)) :
    ∃ T, PBd Γ T ∧ ∀ i B, T i ≤ B → s.Cheap (t i) B (T i) := by
  obtain ⟨_, hT, mean⟩ := hs.mean
  have o : (asking s t).Le gauged fun p => ⟨p.2.1, ((h _).of_top _ p.2.2).1⟩ :=
    .of_two (PolyT.const _).1 .var (hD.weaken.of_le fun p => units_mono ((h _).of_top _ p.2.2).2.2)
  obtain ⟨T₁, hT₁, le⟩ := (hT.le o).of_ext (small_asked ht)
  obtain ⟨T₂, hT₂, coin⟩ := (servedIn_coin hs ht).events
  refine ⟨_, hT₁.max hT₂, fun i B hB => ⟨fun I asked => ?_,
    fun n asked => (coin i n asked).trans (Nat.cast_le.2 (le_max_right ..))⟩⟩
  have below := (le i I asked).trans (le_max_left _ (T₂ i))
  have call := mean _ B (below.trans hB)
  exact ⟨call.prep.trans (Nat.cast_le.2 below), fun X hX => (call.draw X hX).trans (Nat.cast_le.2 below), call.gaussian⟩

/-- Only the sizes and the spaces of the circuits have the factor `units D`. -/
theorem Good.exists_bounded (hB : PolyU Γ B) : ∃ R, PBd Γ R ∧ ∃ d, PBd Γ d ∧ ∃ q, PBd Γ q ∧
    ∀ i, s.Bounded (t i) (B i) (R i) (d i) (q i * units (D i)) := by
  have hI : Poly (asking s t) fun p => p.2.1 := .var
  have over {x n} (hx : Computes (asking s t) fun p => x p.2.1) (hn : PBd (budgeted x) n) :
      Γ.Bdd fun i m => ∀ I (asked : (t i).Asked (baseAns s.cs) (.inl I)),
        n ⟨⟨I, ((h i).of_top _ asked).1⟩, ⟨B i⟩, trivial⟩ ≤ m :=
    have valid : (asking s t).Le (instances x) fun p => ⟨p.2.1, ((h _).of_top _ p.2.2).1⟩ := .of_sz hx hI.leafCount
    (hn.le (valid.cut hB.weaken fun _ => trivial)).of_ext (small_asked ht)
  have small : Small (budgeted enc) (fun p => GramAux p.1.1.key) fun p => s.Prepared p.2.1.n p.1.1.key :=
    hs.small.along (Δ := budgeted enc) (φ := id) (.same fun _ => rfl)
  have absorb {i d d' q q' u} {J : Stream} (under : J.Under d q u u) (le : d ≤ d') (le' : q ≤ q')
      (dim : u ≤ units (D i)) : J.Under d' (q' * units (D i)) 1 1 :=
    (under.mono le le').absorb (dim.trans_eq (mul_one _).symm) (dim.trans_eq (mul_one _).symm)
  have dim {i I} (asked : (t i).Asked (baseAns s.cs) (.inl I)) : IntLat.TT 0 I.D 1 ≤ units (D i) :=
    (IntLat.TT_le_units _).trans (Nat.cast_le.2 (units_mono ((h i).of_top _ asked).2.2))
  let call {i I} (asked : (t i).Asked (baseAns s.cs) (.inl I)) : (budgeted enc).ι :=
    ⟨⟨I, ((h i).of_top _ asked).1⟩, ⟨B i⟩, trivial⟩
  obtain ⟨_, hR₀, spaced⟩ := hs.spaced
  obtain ⟨R₀, hR₀, prepR⟩ := over hI.instance_key.1 hR₀
  obtain ⟨_, hd₀, _, hq₀, prep⟩ := hs.fits_prep
  obtain ⟨d₀, hd₀, prepD⟩ := over hI.instance_key.1 hd₀
  obtain ⟨q₀, hq₀, prepQ⟩ := over hI.instance_key.1 hq₀
  obtain ⟨_, hR₁, events⟩ := hs.timed_draw.events
  obtain ⟨_, hR₁, anyR⟩ := hR₁.of_ext small
  obtain ⟨R₁, hR₁, drawR⟩ := over hI.1 hR₁
  obtain ⟨_, hd₁, _, hq₁, draw⟩ := hs.timed_draw.fits
  obtain ⟨_, hd₁, anyD⟩ := hd₁.of_ext small
  obtain ⟨d₁, hd₁, drawD⟩ := over hI.1 hd₁
  obtain ⟨_, hq₁, anyQ⟩ := hq₁.of_ext small
  obtain ⟨q₁, hq₁, drawQ⟩ := over hI.1 hq₁
  obtain ⟨R₂, hR₂, coinR⟩ := (servedIn_coin hs ht).events
  obtain ⟨d₂, hd₂, q₂, hq₂, coin⟩ := (servedIn_coin hs ht).fits
  refine ⟨_, (hR₀.max hR₁).max hR₂, _, (hd₀.max hd₁).max hd₂, _, (hq₀.max hq₁).max hq₂, fun i =>
    ⟨fun I o => ⟨?_, ?_⟩, fun I o X hX => ⟨?_, ?_⟩,
      fun n o => ⟨(coinR i n o).trans (Nat.cast_le.2 (le_max_right ..)), ?_⟩⟩⟩
  · exact (spaced _).mono ((prepR i I o).trans (by omega))
  · exact (prep _).mono fun _ under =>
      absorb under ((prepD i I o).trans (by omega)) ((prepQ i I o).trans (by omega)) (dim o)
  · exact (events ⟨call o, X, hX⟩).trans (Nat.cast_le.2 ((anyR _ X hX).trans ((drawR i I o).trans (by omega))))
  · exact (draw ⟨call o, X, hX⟩).mono fun _ under =>
      absorb under ((anyD _ X hX).trans ((drawD i I o).trans (by omega)))
        ((anyQ _ X hX).trans ((drawQ i I o).trans (by omega))) (dim o)
  · exact (coin i n o).mono fun _ under =>
      absorb under (le_max_right ..) (le_max_right ..) (Nat.one_le_cast.2 units_pos)

end Pair

/-- The algorithms `𝒜₀`, `𝒜₁` of Corollary 1.5 over the sampler `t` of Proposition 7.3, the second with the input `b`,
`Σ`, `c'`, `ε` of Lemma 9.6 (c), and the random bits `u`. -/
@[expose]
noncomputable def serverPair (t : ∀ q, Alg runSig (drawSig.Answer q)) (u : ∀ n, Alg runSig (coinSig.Answer n)) :
    Pair where
  cs := 4
  prep _ k := if k.1 = 0 then .pure 0 else (prepare k.2).subst t
  draw _ I X := if I.D = 0 then .pure 0 else (gaussFor I.b X I.S I.c I.eps).subst t
  coin := u

private theorem copies_le {m : ℕ} (hm : m ≠ 0) :
    (parN (m + 1) (145 * m ^ 2) + 1 : ℝ) ≤ ((8 * m) ^ 80 : ℕ) * IntLat.TT 0 m 1 :=
  have : (1 : ℚ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have count := par_count m.succ_pos (by nlinarith) (Nat.pos_of_ne_zero hm) le_rfl le_rfl
  (parN_add_one_le_TT le_rfl m.succ_pos count).trans_eq (by simp [IntLat.TT, mul_comm])

variable {t : ∀ q, Alg runSig (drawSig.Answer q)} (h : Server t)
include h

private theorem short {I : SamplingInstance} {X} (hD : I.D ≠ 0)
    (o : (if I.D = 0 then .pure 0 else (prepare I.b).subst t : Alg runSig _).Out runLaws.ans X) :
    IsShortDual I.b X ((12 * I.D) ^ 2) := h.sure_prepare (Nat.pos_of_ne_zero hD) X (by rwa [ite_eq_right hD] at o)

/-- Proof of Corollary 9.9, «one may instead count»: `𝒜₀` repeats the algorithm of Proposition 7.5, which does not fail
without a run of a circuit, since it fails with probability less than one. -/
private theorem Server.spaced_prepare {m E : ℕ} {G : Matrix (Fin m) (Fin m) ℤ} (pos : 0 < m) (form : Matrix.PosDef G)
    (events : ((dual G (1 / 2)).subst t).events (.on runLaws.ans) ≤ E) :
    Spaced runLaws.ans ⊤ (2 * E + 1) ((prepare G).subst t) := by
  refine Spaced.retry (t := (dual G (1 / 2)).subst t) (.of_events events)
    (not_out_of_prob (L := runLaws) (P := (· = none)) ?_ rfl)
  refine (h.prob_dual pos form one_half_pos le_rfl).trans_lt ?_
  simp [ENNReal.ofReal_inv_of_pos]

variable {u : ∀ n, Alg runSig (coinSig.Answer n)}

/-- Lemma 9.6 (c), the printed bound `T(D, β)` for `𝒜₀`. -/
private theorem Server.timed_prep : Timed (instances fun I => enc I.key) runLaws
    (fun I => (serverPair t u).prep 0 I.1.key) (fun I => IntLat.TT 0 I.1.D 1) fun I => IntLat.TT 0 I.1.D 1 := by
  have hb : Poly (instances fun I => enc I.key) fun I => I.1.b :=
    ⟨Computes.inp.tl, PBd.sz.of_le fun I => (Nat.le_add_right ..).trans leafCount_b_add_le⟩
  have hm : PolyU (instances fun I => enc I.key) fun I => I.1.D := by poly
  exact .ite (hm.toPoly.eq (.const 0)) (.pure (Poly.matrix_zero (.fin hm) (.fin hm) (.const (0 : ℤ))).weakenSub)
    ((h.timed_prepare hm.weakenSub hb.weakenSub (fun p => Nat.pos_of_ne_zero p.2) fun p =>
      isForm_of_valid p.1.2).absorb (by poly) (fun p => copies_le p.2) fun p => copies_le p.2)

/-- Lemma 9.6 (c), the printed bound `T(D, β)` for `𝒜₁`. -/
private theorem Server.timed_draw :
    Timed ((instances enc).ext (fun I => GramAux I.1.key) fun I => (serverPair t u).Prepared 0 I.1.key) runAll
      (fun p => (serverPair t u).draw 0 p.1.1 p.2.1) (fun p => IntLat.TT 0 p.1.1.D 1)
      fun p => IntLat.TT 0 p.1.1.D 1 := by
  have hI : Poly (instances enc) fun I => I.1 := ⟨.inp, .sz⟩
  have hm : PolyU (instances enc) fun I => I.1.D := hI.instance_b.enum_of_matrix.card.congr fun _ => by simp
  have hε : Poly (instances enc) fun I => I.1.eps := .ite' hI.instance_eighth.eq_true (.const _) (.const _)
  exact .ite (hm.toPoly.eq (.const 0)).weaken (.pure (Poly.pi_zero (.fin hm) (.const (0 : ℤ))).weaken⁺)
    ((h.timed_gaussFor hm.weaken⁺ hI.instance_b.weaken⁺ hI.instance_S.weaken⁺
      hI.instance_c.weaken.weakenSub hε.weaken.weakenSub Poly.var.weakenSub (fun p => p.1.1.2)
      fun p => valid_instDraw p.1.1.2 p.2 (short h p.2 p.1.2.2)).absorb
      (by poly) (fun p => copies_le (m := p.1.1.1.D) p.2)
      fun p => copies_le (m := p.1.1.1.D) p.2)

private theorem Server.gaussian {I : SamplingInstance} (hI : I.Valid) {X} (hX : (serverPair t u).Prepared 0 I.key X)
    (f) :
    ((serverPair t u).draw 0 I X).wp (runLaws.fn 0) 0 f ≤ (gaussOn (sampAns 4)).fn 0 I f := by
  dsimp only [serverPair]
  by_cases hD : I.D = 0 <;> [erw [ite_eq_left hD]; erw [ite_eq_right hD]]
  · exact le_gaussOn_zero hD (sampAns_of_rank_zero hD 0) f
  · have v := valid_instDraw hI hD (short h hD hX)
    refine (h.refines.wp _ v f).trans (add_le_add le_rfl (iSup₂_le fun μ hμ => le_iSup₂_of_le μ
      ⟨fun _ => (congrArg _ (law_instDraw hI X)).ge.trans (hμ.1 v), fun y hy => ?_⟩ le_rfl))
    exact sampAns_of_fits hI (Nat.pos_of_ne_zero hD) (short h hD hX) (hμ.2 y hy)

private theorem Server.spaced : ∃ R, PBd (instances fun I => enc I.key) R ∧
    ∀ I, Spaced runLaws.ans ⊤ (R I) ((serverPair t u).prep 0 I.1.key) := by
  have hb : Poly (instances fun I => enc I.key) fun I => I.1.b :=
    ⟨Computes.inp.tl, PBd.sz.of_le fun I => (Nat.le_add_right ..).trans leafCount_b_add_le⟩
  have hm : PolyU (instances fun I => enc I.key) fun I => I.1.D := by poly
  let Δ := (instances fun I => enc I.key).sub fun I => I.1.D ≠ 0
  obtain ⟨E, hE, events⟩ := (h.timed_dual (Γ := Δ) hm.weakenSub hb.weakenSub
    (fun p => Nat.pos_of_ne_zero p.2) (fun p => isForm_of_valid p.1.2) (.const (1 / 2))).events
  refine ⟨_, ((PBd.const 2).mul hE.of_sub).add (.const 1), fun I => ?_⟩
  dsimp only [serverPair]
  by_cases hD : I.1.D = 0 <;> [erw [ite_eq_left hD]; erw [ite_eq_right hD]]
  · exact Spaced.pure.mono (Nat.zero_le _)
  · exact h.spaced_prepare (Nat.pos_of_ne_zero hD) (isForm_of_valid I.2)
      ((events ⟨I, hD⟩).trans_eq (by rw [dite_eq_left hD]))

private theorem Server.small_prepared : Small (instances fun I => enc I.key) (fun I => GramAux I.1.key)
    fun I => (serverPair t u).Prepared 0 I.1.key := (h.timed_prep (u := u)).feas.small

/-- Lemma 9.6 (c), in the form that 9.9 uses; the printed form is `IntLat.hyp_sampler`. The algorithms do not depend on
the budget. -/
theorem Server.good (hu : Coins u) : (serverPair t u).Good where
  sure _ I hI X hX := by
    dsimp only [serverPair]
    by_cases hD : I.D = 0 <;> [erw [ite_eq_left hD]; erw [ite_eq_right hD]]
    · exact .pure (sampAns_of_rank_zero hD 0)
    · exact .step_bind <| .step_bind <| .step_bind <| .step_bind <| .step_bind <|
        (h.refines.sure (instDraw I X)).mono fun _ => sampAns_of_fits hI (Nat.pos_of_ne_zero hD) (short h hD hX)
  mean := by
    obtain ⟨_, hE₀, prep⟩ := (h.timed_prep (u := u)).events
    obtain ⟨_, hE₁, draw⟩ := (h.timed_draw (u := u)).events
    obtain ⟨_, hE₁, anyOutput⟩ := hE₁.of_ext (h.small_prepared.via (Δ := instances enc) id .sz)
    refine ⟨_, (hE₀.via (Γ := gauged) id .one_of_two).max (hE₁.via (Γ := gauged) id .one_of_two),
      fun I _ _ => ⟨?_, fun X hX => ?_, fun _ => h.gaussian (u := u) I.2⟩⟩
    · exact (prep I).trans (Nat.cast_le.2 (le_max_left ..))
    · exact (wp_mono_laws runLaws_subset le_rfl le_rfl).trans
        ((draw ⟨I, X, hX⟩).trans (Nat.cast_le.2 ((anyOutput I X hX).trans (le_max_right ..))))
  small := (h.small_prepared (u := u)).weaken
  feas_prep := (h.timed_prep (u := u)).feas.weaken
  fits_prep :=
    have ⟨_, hd, _, hq, fits⟩ := (h.timed_prep (u := u)).fits
    ⟨_, hd.weaken, _, hq.weaken, fun p => fits p.1⟩
  spaced :=
    have ⟨_, hR, spaced⟩ := h.spaced (u := u)
    ⟨_, hR.weaken, fun p => spaced p.1⟩
  timed_draw := (h.timed_draw (u := u)).le Ctx.Le.refl.ext.under
  coins := hu

end Sampler

end QL
