/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Zero.Trusted.Filtration
public import QL.P01.Zero.Trusted.Oracles
public import QL.P01.Counts.Theorems.Spaced
public import QL.Close.Letters.Close
import QL.Run.Texts.Records
import QL.Close.Vegas.Exists
import QL.Num.Logs.Basic

/-! # Algorithms with a sampling oracle, and Theorem A (a), (c), on the trusted machine -/

public section

namespace QL.ModuleLattices

open Alg Common Real
open scoped ENNReal

/-! ## The oracles -/

section
variable {cs : ℕ} {I : SamplingInstance}

/-- The answers for which the tree programs are made. -/
private def heard (cs : ℕ) : AllowedAnswers (askSig sampSig.Query sampSig.Answer) :=
  fun I o => ∃ y ∈ o, sampAns (2 * cs) I y

private theorem sure_spoken : ∀ q, (spoken q).Sure (AllowedAnswers.add ⊤ (heard cs)) (baseAns (2 * cs) q)
  | .inl _ => by
    rintro _ ⟨_, ⟨y, rfl, short⟩, rfl⟩
    exact short
  | .inr _ => fun _ _ => trivial

variable {α : Type} {t : Alg SamplingAndCoins α} {D z : ℕ} (calls : t.Asks (baseAns (2 * cs)) (OnInstanceOf D z))
include calls

private theorem asked_spoken (asked : (t.subst spoken).Asked (AllowedAnswers.add ⊤ (heard cs)) (.inr I)) :
    OnInstanceOf D z (.inl I) := by
  refine Asks.subst_asked (ok' := Sum.elim ⊤ fun I => OnInstanceOf D z (.inl I)) (fun q _ => sure_spoken q) ?_ _ asked
  rintro (I | n) asked
  exacts [.bind (.ask (calls _ asked)) fun _ _ => .pure, .ask trivial]

private theorem allowed {L : Laws sampSig} (brief : ∀ I, L I ⊆ Laws.on (IsBrief cs) I) :
    AllowedAsk (fun _ => heard cs) (t.subst spoken) fun I => PMF.map some '' L I := by
  rintro _ I asked _ ⟨μ, mem, rfl⟩ o possible -
  obtain ⟨y, drawn, rfl⟩ := (PMF.mem_support_map_iff ..).1 possible
  have valid := asked_spoken calls asked
  exact ⟨y, rfl, sampAns_of_bitSize_le (brief I mem y drawn valid.1 valid.2.1)⟩

private theorem events_spoken :
    (t.subst spoken).events (Laws.fair.add (S' := askSig _ _) (gaussians cs)) ≤ t.events (gaussBits (2 * cs)) := by
  refine (wp_subst ..).trans_le (wp_mono_fn (good_gaussBits _ _) le_rfl ?_)
  rintro (I | n) asked f
  · refine add_le_add_right (iSup₂_le ?_) _
    rintro _ ⟨μ, mem, rfl⟩
    have valid := calls _ asked
    exact (PMF.tsum_map_mul ..).trans_le (le_iSup₂_of_le μ
      ⟨mem.1, fun y drawn => sampAns_of_bitSize_le (mem.2 y drawn valid.1 valid.2.1)⟩ le_rfl)
  · rfl

private theorem asks_brief : t.Asks ((IsBrief cs).add ⊤) (OnInstanceOf D z) := fun q asked => by
  refine calls q ((mono_of_asked ?_).2 q asked)
  rintro (I | n) asked y brief
  exacts [sampAns_of_bitSize_le (brief (calls _ asked).1 (calls _ asked).2.1), trivial]

end

/-- The bounds may be increased. -/
theorem _root_.QL.Part3.Samples.mono {α β : Type} [Enc α] [Enc β] {F cs} {x : α} {t : Alg SamplingAndCoins β}
    {good good'} {D D' B B' : ℕ} {T T' : ℝ} (h : Part3.Samples F cs x t good D B T) (imp : ∀ o, good o → good' o)
    (hD : D ≤ D') (hB : B ≤ B') (hT : T ≤ T') : Part3.Samples F cs x t good' D' B' T' :=
  { h with
    outputs := h.outputs.mono imp
    calls := h.calls.mono fun
      | .inl _ => fun ⟨valid, pos, dim, short⟩ => ⟨valid, pos, dim.trans hD, short.trans hB⟩
      | .inr _ => id
    steps K speaks kept := have run := h.steps K speaks kept
      ⟨run.terminates, fun T => (run.steps T).trans (ENNReal.ofReal_le_ofReal hT)⟩ }

/-! ## Algorithms with a sampling oracle on the trusted machine, in time `2^(C log² 2n) (m_* β)^C` -/

/-- With the sampling oracles for `c_s` the tree program `R` carries out `u` on `x`, in `2^(a log² 2n) z` steps on
average if the oracle is Gaussian, and with calls on instances of dimension at most `D`; the number `z` bounds all
lengths and the space. -/
structure RunsWithin (cs a n D z : ℕ) (R x : BinaryTree) {γ : Type} [Enc γ] (u : Alg SamplingAndCoins γ) : Prop where
  size : x.size ≤ z
  runs : RunsIn (gaussian (2 * cs)) R x u ⊤ (quasiR a n) z (z + 3) z z
  calls : u.Asks (baseAns (2 * cs)) (OnInstanceOf D z)
  notes : u.Notes (baseAns (2 * cs)) (·.size ≤ z)

theorem pow_mul_pow_le {m β i j n : ℕ} (hm : 0 < m) (hβ : 0 < β) (h : i + j ≤ n) : m ^ i * β ^ j ≤ (m * β) ^ n :=
  calc _ ≤ (m * β) ^ i * (m * β) ^ j :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hβ) _)
          (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hm) _)
    _ ≤ _ := (pow_add ..).ge.trans (Nat.pow_le_pow_right (Nat.mul_pos hm hβ) h)

/-- The printed bounds are at most a power of `m β`. -/
theorem _root_.QL.SamplesIn.within {γ : Type} [Enc γ] {cs a n m β z : ℕ} {e : Expo (ℕ × ℕ)} {R x : BinaryTree}
    {u : Alg SamplingAndCoins γ} {P} (h : SamplesIn (2 * cs) R x u P (quasiR a n) m β e) (pos : 0 < m) (hβ : 0 < β)
    (hz : (m * β) ^ (e.sum.1 + e.sum.2) ≤ z) (hx : x.size ≤ z) {cnt r} (spaced : Spaced ⊤ cnt r u) :
    RunsWithin cs a n m z R x u := by
  have le {p : ℕ × ℕ}
      (hp : p.1 + p.2 ≤ e.sum.1 + e.sum.2 := by simp only [Expo.sum, Prod.fst_add, Prod.snd_add]; omega) :
      powers m β p ≤ z := (pow_mul_pow_le pos hβ hp).trans hz
  have run := h.toRunsIn.mono (mul_le_mul_right (Nat.cast_le.2 (le (p := e.steps))) _)
    ((le (p := e.calls)).trans (Nat.le_add_right _ 3)) (le (p := e.out)) (le (p := e.space))
  exact ⟨hx, { run with solves := { run.solves with sure := fun _ _ => trivial } },
    h.calls.mono fun q fits => fits.1.mono le_rfl (le (p := e.calls)) q, SimY.notes run.space spaced.of_top⟩

/-- The same for an input of size at most `β`, and `m ≤ m'`. -/
theorem _root_.QL.SamplesIn.within_succ {γ : Type} [Enc γ] {cs a n m m' β : ℕ} {e : Expo (ℕ × ℕ)} {R x : BinaryTree}
    {u : Alg SamplingAndCoins γ} {P} (h : SamplesIn (2 * cs) R x u P (quasiR a n) m β e) (pos : 0 < m) (hm : m ≤ m')
    (hx : x.size ≤ β) {cnt r} (spaced : Spaced ⊤ cnt r u) :
    RunsWithin cs a n m ((m' * β) ^ (e.sum.1 + e.sum.2 + 1)) R x u :=
  have hβ : 0 < β := (BinaryTree.size_pos _).trans_le hx
  h.within pos hβ ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hm) _).trans
    (Nat.pow_le_pow_right (Nat.mul_pos (pos.trans_le hm) hβ) (Nat.le_succ _)))
    (hx.trans ((Nat.le_mul_of_pos_left _ (pos.trans_le hm)).trans (Nat.le_self_pow (by omega) _))) spaced

section
variable {ι : Type} {γ : ι → Type} [∀ i, Enc (γ i)] (R : BinaryTree) (x : ι → BinaryTree)
  (u : ∀ i, Alg SamplingAndCoins (γ i))

/-- An input, a constant `c_s` and bounds within which `R` runs. -/
structure Case : Type where
  i : ι
  (cs a n D z : ℕ)
  within : RunsWithin cs a n D z R (x i) (u i)

/-- All cases, with a size that has room for the answers of the oracles. -/
@[expose, reducible] def cases : Ctx := ⟨Case R x u, fun c => x c.i, fun c => (2 * c.z + 2) ^ (2 * c.cs + 1)⟩

variable {R x u}

theorem Case.feas : Feas (cases R x u) (fun c => baseAns (2 * c.cs)) fun c => u c.i :=
  have bound : PBd (cases R x u) Case.z :=
    PBd.sz.of_le fun c => le_trans (by omega) (Nat.le_self_pow (Nat.succ_ne_zero _) (2 * c.z + 2))
  .intro bound bound bound (·.within.runs.space) (.of_le bound (·.within.runs.out)) (bound.add (.const 3))
    (·.within.runs.asks) (.of_le bound (·.within.notes))

end

/-- The calls as messages take polynomial time. -/
private theorem feas_spoken {Γ : Ctx} {cs m : Γ.ι → ℕ} {P : Γ.ι → SamplingAndCoins.Query → Prop} (hm : PBd Γ m)
    (short : ∀ i I, P i (.inl I) → leafCount I ^ (2 * cs i) ≤ m i) :
    Feas (Γ.query (fun _ => SamplingAndCoins) P) (fun p => AllowedAnswers.add ⊤ (heard (cs p.1))) fun p =>
      spoken p.2.1 := by
  refine .query_add (S := fun _ => sampSig) (S' := fun _ => coinSig) (h := fun _ => spoken)
    (ans := fun i => AllowedAnswers.add ⊤ (heard (cs i))) ?_
    (.inl (t := fun p => .ask (S := coinSig) _) (.coin (@Poly.var _ _ (fun _ => ⟨InterfaceCode.q (S := coinSig)⟩) _)))
  let Δ := Γ.ext (fun _ => SamplingInstance) fun i I => P i (.inl I)
  have posed : Poly Δ fun p => p.2.1 := .var
  have dimension := posed.instance_b.enum_of_matrix
  refine .bind (.ask ((PolyT.const _).cons posed) (.of_le ((PBd.const 2).add hm.weaken) ?_)) (.pure ?_)
  · rintro p _ ⟨y, rfl, brief⟩
    exact Nat.add_le_add_left (le_trans brief (short _ _ p.2.2)) 2
  · exact by poly

/-- The constant of the statements, from that of the program on the machine and the exponents for `c_s`. -/
@[expose] def constFor (d cs a A : ℕ) : ℕ := (A + 2) * (2 * cs + 2) * (d + 1) + a

/-- The lengths of the instances, and the steps for an input of `l` bits. -/
theorem le_pow_constFor {M d cs a A C : ℕ} (two : 2 ≤ M) (hC : constFor d cs a A ≤ C) : 2 * M ^ A ≤ M ^ C ∧
    ∀ l ≤ 2 * M ^ A, (M ^ A + 1) * (l + (2 * M ^ A + 2) ^ (2 * cs + 1) + (2 * M ^ A) ^ cs + 2) ^ d ≤ M ^ C := by
  set e := (A + 2) * (2 * cs + 2)
  have power {i j} (le : i ≤ j) : M ^ i ≤ M ^ j := Nat.pow_le_pow_right (by omega) le
  have pos : 0 < M ^ A := Nat.pow_pos (by omega)
  have exponent : e * (d + 1) ≤ C := le_self_add.trans hC
  have twice : 2 * M ^ A + 2 ≤ M ^ (A + 2) := by
    rw [pow_add]
    nlinarith [Nat.pow_le_pow_left two 2]
  have room : M ^ (A + 2) ≤ M ^ e := power (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨(Nat.le_add_right _ 2).trans (twice.trans (room.trans
    (power ((Nat.le_mul_of_pos_right _ d.succ_pos).trans exponent)))), fun l input => ?_⟩
  set Z := (2 * M ^ A + 2) ^ (2 * cs + 1)
  have first : 2 * M ^ A + 2 ≤ Z := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have answers : (2 * M ^ A) ^ cs ≤ Z :=
    (Nat.pow_le_pow_left (Nat.le_add_right _ 2) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have lengths : l + Z + (2 * M ^ A) ^ cs + 2 ≤ M ^ e :=
    calc _ ≤ Z * (2 * M ^ A + 2) := by nlinarith
      _ ≤ _ := (pow_succ ..).ge.trans ((Nat.pow_le_pow_left twice _).trans_eq (pow_mul ..).symm)
  calc _ ≤ M ^ e * (M ^ e) ^ d := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left lengths _)
    _ ≤ _ := (pow_succ' ..).ge.trans ((pow_mul ..).ge.trans (power exponent))

/-- The text `t` asks for at most `B` random bits at a time; `F` makes at most `(R + 1) B` steps for each exchange with
the oracle or the coin if `t` makes at most `R` rounds for each call. -/
@[expose] def PacedBy {α β : Type} [Enc α] (F : Crypto.Prog (Crypto.Adjoin (Crypto.Adjoin Empty)) Empty) (cs : ℕ)
    (x : α) (t : Alg SamplingAndCoins β) (B : ℕ) : Prop :=
  t.Asks ((IsBrief cs).add ⊤) (Sum.elim ⊤ (· ≤ B)) ∧ ∀ R, Spaced ⊤ Common.Proper R t → ∀ T O,
    ∀ r ∈ runsWith (ar := oracleAndCoin (64 * 1)) F [(wordsOf x).length] T (wordsOf x) O 0,
      Letter.AnswersFit (samplers cs) (bitSize · ^ cs) r.side.base.log → r.cost ≤ (r.side.length + 1) * ((R + 1) * B)

/-- A call that counts is a message or a positive number of coins. -/
private theorem spaced_spoken {α : Type} {t : Alg SamplingAndCoins α} {cs R : ℕ} (spaced : Spaced ⊤ Common.Proper R t) :
    Spaced (AllowedAnswers.add ⊤ (heard cs)) (Sum.elim (fun n : ℕ => n ≠ 0) ⊤) (R * (1 + 1) + 1) (t.subst spoken) := by
  refine spaced.subst (fun _ _ _ _ => trivial) ?_ ?_
  · rintro (I | n) -
    exacts [Spaced.ask.bind_pure, .ask]
  · rintro (I | n) - counted a
    exacts [fun ⟨_, out, _⟩ => out.2 trivial, fun out => out.2 (Nat.ne_of_gt counted)]

/-- ONE program executes the program `R`, or what follows from it, with a sampling oracle, whatever `c_s` is; the bounds
are powers of `M = m_* β`. -/
theorem exists_samples {ι : Type} {α β γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (γ i)]
    {x : ∀ i, α i} {u : ∀ i, Alg SamplingAndCoins (γ i)} {t : ∀ i, Alg SamplingAndCoins (β i)} {R : BinaryTree}
    (feas : Feas (cases R (fun i => enc (x i)) u) (fun c => baseAns (2 * c.cs)) fun c => t c.i)
    (asks : ∀ i ans ok, (u i).Asks ans ok → (t i).Asks ans ok) (events : ∀ i L, (t i).events L ≤ (u i).events L) :
    ∃ᵈ (F : Tape.Source) (d : ℕ), ∀ cs a A C, constFor d cs a A ≤ C → ∀ i (n D M : ℕ) good, 2 ≤ M →
      RunsWithin cs a n D (M ^ A) R (enc (x i)) (u i) → (t i).Sure ⊤ good →
        Part3.Samples F.oracle cs (x i) (t i) good D (M ^ C) (2 ^ (C * log (2 * n) ^ 2) * M ^ C) ∧
          PacedBy F.oracle cs (x i) (t i) (M ^ C) := by
  let Δ := cases R (fun i => enc (x i)) u
  let Γ := untoldCtx (fun p : Δ.ι × ℕ => Δ.sz p.1 + p.2) fun p => x p.1.i
  have size : PBd Γ fun p => Δ.sz p.1 := pbd_untold.of_le fun _ => Nat.le_add_right ..
  have calls (c : Δ.ι) := asks _ _ _ c.within.calls
  have given : Feas Γ (fun p => baseAns (2 * p.1.cs)) fun p => t p.1.i :=
    feas.le (Δ := Γ) (.of_sz .inp size)
  have room (p : Γ.ι) I (asked : (t p.1.i).Asked (baseAns (2 * p.1.cs)) (.inl I)) :
      leafCount I ^ (2 * p.1.cs) ≤ Δ.sz p.1 :=
    have short : leafCount I ≤ p.1.z := (calls p.1 (.inl I) asked).2.2.2
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have text : Feas Γ (fun p => AllowedAnswers.add ⊤ (heard p.1.cs)) fun p => (t p.1.i).subst spoken :=
    given.subst (feas_spoken (Γ := Γ) (cs := fun p => p.1.cs) size room) (fun _ q _ => sure_spoken q)
      (by rintro _ (_ | _) <;> trivial)
  obtain ⟨s, closes⟩ := exists_gambler (u := fun c _ => Δ.sz c) (x := fun c => x c.i)
    (t := fun c => (t c.i).subst spoken) (ans := fun c _ => heard c.cs) text
    (.pi Poly.var.instance_b.enum_of_matrix .int)
  refine ⟨s.1, s.2, fun cs a A C hC i n D M good two within sure => ?_⟩
  replace closes := closes ⟨i, cs, a, n, D, _, within⟩
  replace calls := calls ⟨i, cs, a, n, D, _, within⟩
  have written {I} (posed : OnInstanceOf D (M ^ A) (.inl I)) : bitSize I ≤ 2 * M ^ A :=
    ((Nat.le_succ _).trans_eq (length_bitsOf I)).trans (Nat.mul_le_mul_left 2 posed.2.2.2)
  obtain ⟨lengths, time⟩ := le_pow_constFor two hC
  have input : bitSize (x i) ≤ 2 * M ^ A :=
    ((Nat.le_succ _).trans_eq (length_bitsOf _)).trans (Nat.mul_le_mul_left 2 within.size)
  have answers I (asked : ((t i).subst spoken).Asked (AllowedAnswers.add ⊤ (heard cs)) (.inr I)) :
      bitSize I ^ cs ≤ (2 * M ^ A) ^ cs := Nat.pow_le_pow_left (written (asked_spoken calls asked)) cs
  obtain ⟨executes, begun, gambles⟩ := closes _ (allowed calls fun _ => le_rfl)
  refine ⟨⟨s.1.classical_oracleWith _, executes, begun, sure, (asks_brief calls).mono ?bits,
    fun K speaks kept => ?steps⟩, (asks_brief calls).mono ?coins, fun R spaced T O r hr kept => ?paced⟩
  case coins =>
    rintro (_ | n) few
    exacts [trivial, le_trans few ((Nat.le_mul_of_pos_left _ two_pos).trans lengths)]
  case paced =>
    refine ((gambles _ _ answers).paced T 0 O r hr kept (Sum.elim (fun n : ℕ => n ≠ 0) ⊤) _ (fun _ => id) fun τ =>
      ((spaced_spoken spaced).wp_refund le_rfl le_rfl 0).trans_eq (add_zero _)).trans ?_
    rw [mul_assoc, show R * (1 + 1) + 1 + 1 = (R + 1) * 2 by ring, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _
      (Nat.succ_le_succ (Nat.pow_pos (by omega)))).trans (time _ input)))
  case bits =>
    rintro (I | _) posed
    exacts [⟨posed.1, posed.2.1, posed.2.2.1, (written posed).trans lengths⟩, trivial]
  case steps =>
    have run := ((closes _ (allowed calls fun _ _ mem => mem.2)).2.2 _ _ answers).vegas _
      (by unfold quasiR; finiteness) ((events_spoken calls).trans ((events ..).trans within.runs.solves.events)) K
      speaks kept
    refine ⟨run.terminates, fun T => (run.steps T).trans ?_⟩
    calc _ ≤ quasiR a n * ((M ^ A + 1) *
          (bitSize (x i) + (2 * M ^ A + 2) ^ (2 * cs + 1) + (2 * M ^ A) ^ cs + 2) ^ s.2 : ℕ) := by
          rw [Nat.cast_mul, ← mul_assoc, Nat.cast_succ (M ^ A), mul_add_one]
          exact mul_le_mul' (add_le_add_right one_le_quasiR _) (Nat.cast_pow ..).ge
      _ ≤ quasiR C n * (M ^ C : ℕ) :=
          mul_le_mul' (quasiR_mono_left (le_add_self.trans hC)) (Nat.cast_le.2 (time _ input))
      _ = _ := by rw [quasiR, ENNReal.ofReal_mul (by positivity), ← Nat.cast_pow, ENNReal.ofReal_natCast]

/-- The outputs of Find are certified from the constant `C₀` on. -/
@[expose] def FindsFrom (C₀ : ℕ) : Prop := ∀ V C, C₀ ≤ C → IsVerify V C → ∀ Λ : ModuleLattice,
  Λ.find.Sure ⊤ fun o => Λ.HasFiltration o.1 ∧ Λ.IsCertificate V C o.1 o.2

theorem exists_sure_find : ∃ᵈ C₀ : ℕ, FindsFrom C₀ :=
  have ⟨c, out⟩ := exists_find_out
  ⟨c, fun _ _ hC hV Λ _ ⟨r, o, e⟩ =>
    have ⟨_, short, v⟩ := out ⟨Λ.query, Λ.valid, Λ.one_le_k⟩ _ Λ.leafCount_query_le r o
    e ▸ hV.plain hC v short⟩

/-- The steps of `F` in terms of the rounds of Find, in the setting of `Finder`. -/
@[expose] def FinderPaced (F : Crypto.Prog (Crypto.Adjoin (Crypto.Adjoin Empty)) Empty) (cs C : ℕ) : Prop :=
  ∀ (Λ : ModuleLattice) β, bitSize Λ.data ≤ β → PacedBy F cs Λ.data Λ.find ((samplingRank C Λ.n Λ.k * β) ^ C)

/-- The bounds of Theorem A (c) for the tree program are powers of `m β`. -/
theorem _root_.QL.FindCosts.within {R cs a e m β} (costs : FindCosts R (2 * cs) Const.CA a e) (Λ : ModuleLattice)
    (le : samplingRank Const.CA Λ.n Λ.k ≤ m) (size : leafCount Λ.data ≤ β) :
    RunsWithin cs a Λ.n (samplingRank Const.CA Λ.n Λ.k)
      ((m * β) ^ (e.sum.1 + e.sum.2 + 1)) R (enc Λ.data) (Λ.query.find Approx.approxN) :=
  have ⟨⟨_, _, spaced⟩, _⟩ := findQuery_spaced (Γ := .of Unit) (x := fun _ => Λ.query) (fun _ => Λ.valid)
    (fun _ => Λ.one_le_k) (.const _) (.const _) (fun _ => .const _) 0
  have short := Λ.leafCount_query.trans_le size
  have cost := costs ⟨Λ.query, Λ.valid, Λ.one_le_k⟩ β short
  Λ.enc_query ▸ (congrArg (samplingRank _ Λ.n) Λ.query_k ▸ cost).within_succ (mStar_pos Λ.one_le_n) le short (spaced ())

/-- Theorem A (c) on the trusted machine, and (a) if the outputs of Find are certified: ONE program executes `R`,
whatever `c_s` is. -/
theorem exists_finder (R : BinaryTree) :
    ∃ᵈ (F : Tape.Source) (d : ℕ), ∀ cs a e, FindCosts R (2 * cs) Const.CA a e → ∀ V C₀,
    (∀ Λ : ModuleLattice, Λ.find.Sure ⊤ fun o => Λ.HasFiltration o.1 ∧ Λ.IsCertificate V C₀ o.1 o.2) →
      Finder F.oracle V C₀ cs (constFor d cs a (e.sum.1 + e.sum.2 + 1) + Const.CA) ∧
        FinderPaced F.oracle cs (constFor d cs a (e.sum.1 + e.sum.2 + 1) + Const.CA) := by
  obtain ⟨F, d, samples⟩ := exists_samples (x := ModuleLattice.data) (u := fun Λ => Λ.query.find Approx.approxN)
    (t := fun Λ : ModuleLattice => Λ.find) (R := R) (Case.feas.bind (.pure (.plain .var)))
    (fun _ _ _ h => h.bind fun _ _ => .pure) fun _ _ => le_rfl
  refine ⟨F, d, fun cs a e costs V C₀ hV => ?_⟩
  simp only [Finder, FinderPaced, ← forall_and]
  intro Λ β short
  set m := samplingRank (constFor d cs a (e.sum.1 + e.sum.2 + 1) + Const.CA) Λ.n Λ.k
  have pos : 1 ≤ samplingRank Const.CA Λ.n Λ.k := mStar_pos Λ.one_le_n
  have le : samplingRank Const.CA Λ.n Λ.k ≤ m := mStar_mono Λ.one_le_n (Nat.le_add_left ..)
  have size : leafCount Λ.data ≤ β := (leafCount_le_length_bitsOf _).trans short
  have two : 2 ≤ m * β := (two_le_bitSize.trans short).trans (Nat.le_mul_of_pos_left _ (pos.trans le))
  exact (samples cs a _ _ (Nat.le_add_right _ Const.CA) Λ _ _ _ _ two (costs.within Λ le size) (hV Λ)).imp_left
    (·.mono (fun _ => id) le le_rfl (by push_cast; rfl))

end QL.ModuleLattices
