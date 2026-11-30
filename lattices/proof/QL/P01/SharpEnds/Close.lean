/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.SharpEnds.Words
public import QL.Quantum.Long.Closings.Pile
import QL.P01.Sharp.Circuit.Bridge
import QL.Data.ZModule.Vectors
import QL.Close.Words.Shown
import QL.Machine.Runs.Halting
public import QL.P01.Sharp.Circuit.Trusted
public import QL.P01.Eight.Isometry.SharpTexts

/-! # Monte Carlo algorithms with the bounds `T_k(m, β)` and `T₁(m, β)` -/

public section

namespace QL.Iso

open Alg QL.Long QL.Pair QL.Sharp
open Crypto (Word)

variable {S : Interface} [InterfaceCode S] {𝒯 : Task S} {t : ∀ q, Alg runSig (S.Answer q)} {M W : S.Query → ℝ}

open scoped Function

/-- A function of the numbers that are told. -/
theorem _root_.QL.Indifferent.told {ι α : Type} {ps : ι → List ℕ} {key : ι → BinaryTree} (f : List ℕ → α) :
    Indifferent (Eq on fun i => (ps i, key i)) fun i => f (ps i) :=
  fun _ _ e => congrArg f (congrArg Prod.fst e)

section
variable {Γ : Ctx} {k m : Γ.ι → ℕ}

/-- `T_k(m, β) = front k m · β^C` -/
@[expose, reducible] noncomputable def front (k m : ℕ) : ℝ :=
  if k = 0 then 1 else ((k * m : ℕ) : ℝ) ^ (2 * Real.logb 2 m)

theorem T_zero (k m : ℕ) : T 0 k m 1 = front k m := by simp [T, front]

theorem gauge_front (hk : PolyU Γ k) (hm : PolyU Γ m) (pos : ∀ i, 1 ≤ k i ∧ 1 ≤ m i)
    (same : Γ.ι → Γ.ι → Prop := ⊥) (blind : Indifferent same fun i => (k i, m i) := by nofun) :
    Gauge Γ (fun i => T 0 (k i) (m i) 1) (fun i => front (k i) (m i)) same := by
  refine (Gauge.of_poly (by poly) same (blind.comp fun x => leadNat x.1 x.2)).absorb
    (((hk.bd.mul hm.bd).pow 2).add (.const 2)) (fun i => (T_zero_le (pos i).1 (pos i).2).trans ?_) fun i => ?_
  · push_cast; gcongr <;> simp
  · have := leadNat_le (m := m i) (pos i).1
    have := one_le_T_zero (k := k i) (m := m i)
    rw [← T_zero]
    push_cast
    nlinarith [sq_nonneg (k i * m i : ℝ)]

theorem _root_.QL.Long.Gauge.floor {M S : Γ.ι → ℝ} {same} (h : Gauge Γ M S same) :
    Gauge Γ (fun i => ⌊M i⌋₊ + 1) S same := by
  obtain ⟨n, p, hn, hp, le⟩ := id h
  refine (Gauge.of_poly hn.1 same hn.2).absorb (hp.add (.const 1)) (fun i => ?_) fun i => (le i).2.trans ?_
  · have floor : ⌊M i⌋₊ ≤ p i * n i := Nat.floor_le_of_le (by exact_mod_cast (le i).1)
    exact_mod_cast (by nlinarith : ⌊M i⌋₊ + 1 ≤ (p i + 1) * (n i + 1))
  · exact mul_le_mul_of_nonneg_right (by simp) (h.pos i).le

theorem front_le {k k' m : ℕ} (hk : k ≤ k') : front k m ≤ front k' m := by
  rw [← T_zero, ← T_zero]
  exact T_zero_mono hk

end

section
variable {Γ : Ctx} {ps : Γ.ι → List ℕ} {input : Γ.ι → List Word} (o : Opens Γ ps input) {q : Γ.ι → S.Query}
  {r c : ℕ → Γ.ι → ℕ} {w : ∀ e i, S.Answer (q i) → Matrix (Fin (r e i)) (Fin (c e i)) ℤ}
include o

/-- ONE program for a task that is solved by circuits of size `T_k(m, β)` and space `T₁(m, β)`. Its levels depend on
the numbers `ps i` and on `key i` only. -/
theorem _root_.QL.Long.Opens.solvesT (key : Γ.ι → BinaryTree) {k m : Γ.ι → ℕ} (h : 𝒯.Solves t M W)
    (hq : PolyT Γ fun i => InterfaceCode.q (q i)) (valid : ∀ i, 𝒯.Valid (q i)) (hk : PolyU Γ k) (hm : PolyU Γ m)
    (pos : ∀ i, 1 ≤ k i ∧ 1 ≤ m i) (blind : Indifferent (Eq on fun i => (ps i, key i)) fun i => (k i, m i))
    (leM : ∀ i, M (q i) ≤ Iso.T 0 (k i) (m i) 1) (leW : ∀ i, W (q i) ≤ Iso.T 0 1 (m i) 1)
    (hw : Printable Γ (fun i => 𝒯.Ok (q i)) w) :
    ∃ᵈ (P : Source) (C : ℕ) (e : ℕ), ∃ Λ, Levels (Eq on fun i => (ps i, key i)) Λ ∧ ∀ i,
      Writes P (ps i) (input i) (Γ.sz i ^ e) (shown (t (q i)) (w e i)) (Λ i) ∧
      Within P.prog (ps i) (input i) (T C (k i) (m i) (Γ.sz i)) (T C 1 (m i) (Γ.sz i))
        (Keeps (k := Γ.sz i ^ e) 𝒯 (q i) (w e i)) :=
  have ⟨P, C, e, Λ, levels, H⟩ := o.solves (fun _ _ => congrArg Prod.fst) (gauge_front hk hm pos _ blind)
    (gauge_front (.un_const 1) hm (fun i => ⟨le_rfl, (pos i).2⟩) _ (blind.comp fun x => (1, x.2)))
    (fun i => front_le (pos i).1) h hq valid leM leW hw
  ⟨P, C, e, Λ, levels, fun i => ⟨(H i).1, (H i).2 C le_rfl⟩⟩

end

/-! ## Written inputs and outputs -/

section
open Five Program

theorem _root_.QL.Program.Succeeds.imp {β : Type} {μ : PMF (Option β)} {good good' : β → Prop} {p}
    (h : Succeeds good p μ) (le : ∀ y, good y → good' y) : Succeeds good' p μ :=
  h.trans (PMF.pr_mono _ fun _ ⟨y, e, holds⟩ => ⟨y, e, le y holds⟩)

open scoped ENNReal in
/-- The word that the program returns begins with a `good` output. -/
theorem _root_.QL.Program.Succeeds.le_outputProb {γ : Type} {s : Setting γ} {P T m p μ} {good : γ → Prop}
    (likely : Succeeds good p μ) (unique : s.Unique) (halts : HaltsOn P s.told s.input T)
    (law : ∀ y, outputWeight P s.told T s.input (fun r : BitVec m => s.Reads r y) = μ.real (some y)) :
    p ≤ outputWeight P s.told T s.input fun r : BitVec m => ∃ y, good y ∧ s.Reads r y := by
  classical
  refine likely.trans (ENNReal.toReal_le_of_le_ofReal (outputWeight_nonneg _) ?_)
  obtain ⟨ν, hν⟩ := Machine.exists_law_avg (K := emptyLaw) (m := m) (QL.Tape.avg_const (haltsOn_iff_ceases.1 halts) 1)
  have point y : μ (some y) = ∑' r, ν r * if s.Reads r y then 1 else 0 := by
    rw [← hν fun r => if s.Reads r y then 1 else 0, emptyLaw_avg_ite (s.Reads · y), law, PMF.ofReal_real]
  rw [← emptyLaw_avg_ite, hν fun r => if ∃ y, good y ∧ s.Reads r y then 1 else 0, PMF.toOuterMeasure_apply]
  calc _ ≤ ∑' o : Option γ, ∑' r, ν r * if ∃ y ∈ o, good y ∧ s.Reads r y then 1 else 0 :=
        ENNReal.tsum_le_tsum fun o => Set.indicator_apply_le' (by rintro ⟨y, rfl, holds⟩; simp [point, holds])
          fun _ => zero_le
    _ ≤ _ := by
        rw [ENNReal.tsum_comm]
        refine ENNReal.tsum_le_tsum fun r => ENNReal.tsum_mul_left.trans_le (mul_le_mul_right ?_ _)
        split_ifs with found
        · obtain ⟨y, -, reads⟩ := found
          refine (tsum_eq_single (some y) fun o ne => ite_eq_right ?_).trans_le (by split <;> simp)
          exact fun ⟨z, e, _, other⟩ => ne (unique _ _ _ other reads ▸ e)
        · exact (ENNReal.tsum_eq_zero.2 fun o => ite_eq_right fun ⟨z, _, both⟩ => found ⟨z, both⟩).le

theorem _root_.QL.Program.ReturnsWithin.within {γ : Type} {s : Setting γ} {P N q p} {good : γ → Prop}
    (h : ReturnsWithin s P N q (Succeeds good p)) :
    ∃ m, Within P s.told s.input N q fun pr : (BitVec m → Prop) → ℝ => p ≤ pr fun r => ∃ y, good y ∧ s.Reads r y :=
  have ⟨unique, m, qubits, T, hT, halts, _, likely, law⟩ := h
  ⟨m, qubits, T, hT, halts, likely.le_outputProb unique halts law⟩

variable [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method] {P : Crypto.Prog Empty Empty} {books : Books}
  {K α β γ : Type} [Enc K] [Enc α] [Enc β] {key : K} {x : α} {N N' s s' : ℕ → ℝ} {ε : ℚ}

/-- More time and space on inputs of `β ≥ 64` bits, and less is claimed of the output. -/
theorem _root_.QL.Five.Solves.mono {t : Alg circuitSig β} {ok ok' good good' : β → Prop}
    (h : Solves P books key x t N s ε ok good) (hN : ∀ β ≥ 64, N β ≤ N' β) (hs : ∀ β ≥ 64, s β ≤ s' β)
    (sure : ∀ y, ok y → ok' y := by exact fun _ => id) (likely : ∀ y, good y → good' y := by exact fun _ => id) :
    Solves P books key x t N' s' ε ok' good' :=
  RunsGiven.mono h (fun β hβ _ => hN β hβ) (fun β hβ _ => hs β hβ) fun _ =>
    .imp (Succeeds.imp · sure) (Succeeds.imp · likely)

/-- The same for outputs that are read off; `β` is at least the length of the input. -/
theorem _root_.QL.Five.SolvesAs.mono {t : Alg circuitSig γ} {output : β → γ} {ok ok' good good' : γ → Prop}
    (h : SolvesAs P books key x t output N s ε ok good) (hN : ∀ β ≥ 64, leafCount x ≤ β → N β ≤ N' β)
    (hs : ∀ β ≥ 64, s β ≤ s' β) (sure : ∀ y, ok y → ok' y := by exact fun _ => id)
    (likely : ∀ y, good y → good' y := by exact fun _ => id) : SolvesAs P books key x t output N' s' ε ok' good' :=
  OnWritten.mono h fun κ _ pos long => .imp_right (·.mono
    (hN _ (by omega) (by have : bitSize x + 1 = _ := length_bitsOf x; omega)) (hs _ (by omega))
    fun _ => .imp (Succeeds.imp · fun _ => sure _) (Succeeds.imp · fun _ => likely _))

theorem _root_.QL.Five.SolvesAs.solves {t : Alg circuitSig β} {ok good : β → Prop}
    (h : SolvesAs P books key x t id N s ε ok good) : Solves P books key x t N s ε ok good :=
  fun κ input given => (h κ input given).imp_left fun ⟨_, _, runs⟩ =>
    (runs.mono fun _ _ run => Option.map_id_apply ▸ run).runsCircuits

end

section
variable [Lagrange.Program] {𝒞 : Circuits} (h : 𝒞.Good) {ι K : Type} {α β : ι → Type} [Enc K] [Enc.Injective K]
  [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc.Injective (β i)] {x : ∀ i, α i} (key : ι → K) {N s : ι → ℝ}
include h

/-- ONE program for texts whose circuits have size `N i` and space `s i` up to polynomial factors. -/
theorem _root_.QL.Sharp.Circuits.Good.exists_solves {u : ∀ i, Alg Five.circuitSig (β i)} {M W : ι → ℝ} {v}
    (ready : Program.Ready x v) (timed : Timed ((Ctx.given x).on v) runAll (fun i => (u i).subst 𝒞.run) M W)
    (hM : Gauge ((Ctx.given x).on v) M N (Eq on key)) (hW : Gauge ((Ctx.given x).on v) W s (Eq on key))
    (le : ∀ i, s i ≤ N i) {ε : ι → ℚ} (pos : ∀ i, 0 ≤ ε i)
    {ok good : ∀ i, β i → Prop} (sure : ∀ i, ((u i).subst 𝒞.run).Sure runLaws.ans (ok i))
    (prob : ∀ i, (((u i).subst 𝒞.run).prob runLaws fun y => ¬good i y) ≤ .ofReal (ε i)) :
    ∃ᵈ (P : Source) (C₀ : ℕ), ∃ books, ∀ C ≥ C₀, ∀ i,
      Five.Solves P.prog books (key i) (x i) (u i) (N i * · ^ C) (s i * · ^ C) (ε i) (ok i) (good i) :=
  have blind {M N} (h : Gauge ((Ctx.given x).on v) M N (Eq on key)) :
      Gauge ((Ctx.given x).on v) M N (Eq on fun i => enc (key i)) := h.apart fun _ _ e => Enc.Injective.inj e
  have ⟨P, C₀, books, H⟩ := ready.exists_runsGiven h.answersOn timed (blind hM) (blind hW) le
  ⟨P, C₀, books, fun C hC i => (H i C hC).imp fun _ below =>
    Program.succeeds_of_below below (mod_cast pos i) (sure i) (by simpa using prob i)⟩

variable {u : ∀ q, Alg Five.circuitSig (S.Answer q)} (via : 𝒞.Via u t) (solves : 𝒯.Solves t M W) {q : ι → S.Query}
include via solves

section
variable {v : ι → BinaryTree} (ready : Program.Ready x v)
  (hq : PolyT ((Ctx.given x).on v) fun i => InterfaceCode.q (q i)) (valid : ∀ i, 𝒯.Valid (q i))
  (hM : Gauge ((Ctx.given x).on v) (fun i => M (q i)) N (Eq on key))
  (hW : Gauge ((Ctx.given x).on v) (fun i => W (q i)) s (Eq on key)) (le : ∀ i, s i ≤ N i)
include ready hq valid hM hW le

/-- ONE program for a task; the query `q i` is computed from what both runs find. -/
theorem _root_.QL.Sharp.Circuits.Good.solvesReady [∀ q, Enc.Injective (S.Answer q)] :
    ∃ᵈ (P : Source) (C₀ : ℕ), ∃ books, ∀ C ≥ C₀, ∀ i, Five.Solves P.prog books (key i) (x i) (u (q i)) (N i * · ^ C)
      (s i * · ^ C) (𝒯.eps (q i)) (𝒯.Ok (q i)) (𝒯.Good (q i)) :=
  have same : (fun i => (u (q i)).subst 𝒞.run) = fun i => t (q i) := funext fun _ => via _
  h.exists_solves key ready (same ▸ solves.served.call hq valid) hM hW le (fun i => (solves.eps _ (valid i)).1)
    (fun i => via _ ▸ solves.implements.sure _ (valid i)) fun i => via _ ▸ solves.implements.prob _ (valid i)

/-- The same if the output is a list `l` of sublattices of `ℤ^r`. -/
theorem _root_.QL.Sharp.Circuits.Good.findsSummands {r : ι → ℕ} (hr : PolyU ((Ctx.given x).on v) r)
    {l : ∀ i, S.Answer (q i) → List (Submodule ℤ (Fin (r i) → ℚ))}
    (hl : Poly (((Ctx.given x).on v).ext _ fun i => (t (q i)).Out runLaws.ans) fun p => l p.1 p.2.1)
    {G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ}
    {L : ∀ i, Submodule ℤ (Fin (r i) → ℤ)}
    (ok : ∀ i a, 𝒯.Ok (q i) a → SummandsOk (G i) (integerVectors _) (ratL (L i)) (l i a))
    (good : ∀ i a, 𝒯.Good (q i) a → SummandsAll (G i) (integerVectors _) (ratL (L i)) (l i a)) :
    ∃ᵈ (P : Source) (C₀ : ℕ), ∃ books, ∀ C ≥ C₀, ∀ i, Five.Solves P.prog books (key i) (x i)
      ((fun a => (l i a).map toInt) <$> u (q i)) (N i * · ^ C) (s i * · ^ C) (𝒯.eps (q i))
      (fun y => SummandsOk (G i) (integerVectors _) (ratL (L i)) (y.map ratL))
      fun y => SummandsAll (G i) (integerVectors _) (ratL (L i)) (y.map ratL) := by
  have sure i := solves.implements.sure _ (valid i)
  have le_std i a (out : (t (q i)).Out runLaws.ans a) P (mem : P ∈ l i a) : P ≤ integerVectors _ :=
    ((ok i a (sure i a out)).le P mem).trans ratL_le_std
  have integral {n} {P : Submodule ℤ (Fin n → ℚ)} (le : P ≤ integerVectors _) : ratL (toInt P) = P :=
    have ⟨_, e⟩ := exists_ratL_eq le; e ▸ congrArg ratL (toInt_ratL _)
  have back i a (out : (t (q i)).Out runLaws.ans a) : ((l i a).map toInt).map ratL = l i a := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id) fun P mem => integral (le_std i a out P mem)).trans (List.map_id _)
  have same i : ((fun a => (l i a).map toInt) <$> u (q i)).subst 𝒞.run =
      (t (q i)).bind fun a => .pure ((l i a).map toInt) := via _ ▸ rfl
  refine h.exists_solves key ready (funext same ▸ (solves.served.call hq valid).map (hl.list_map
    (poly_toInt hr.weaken⁺ .var fun p => le_std _ _ p.1.2.2 _ p.2.2))) hM hW le (fun i => (solves.eps _ (valid i)).1)
    (fun i => same i ▸ Sure.bind (fun _ => id) fun a out => .pure ((back i a out).symm ▸ ok i a (sure i a out)))
    fun i => same i ▸ (prob_bind_pure _).trans_le ((prob_mono fun a out => mt fun all =>
      (back i a out).symm ▸ good i a all).trans (solves.implements.prob _ (valid i)))

end

variable (hq : PolyT (.given x) fun i => InterfaceCode.q (q i)) (valid : ∀ i, 𝒯.Valid (q i))
  (hM : Gauge (.given x) (fun i => M (q i)) N (Eq on key)) (hW : Gauge (.given x) (fun i => W (q i)) s (Eq on key))
  (le : ∀ i, s i ≤ N i)
include hq valid hM hW le

/-- ONE program for a task; it computes the query `q i` from the input `x i`. -/
theorem _root_.QL.Sharp.Circuits.Good.solvesTask [∀ q, Enc.Injective (S.Answer q)] :
    ∃ᵈ (P : Source) (C₀ : ℕ), ∃ books, ∀ C ≥ C₀, ∀ i, Five.Solves P.prog books (key i) (x i) (u (q i)) (N i * · ^ C)
      (s i * · ^ C) (𝒯.eps (q i)) (𝒯.Ok (q i)) (𝒯.Good (q i)) :=
  h.solvesReady key via solves .now hq valid hM hW le

end

/-- An execution of the first part and of the rounds of `ρ` is one of `u`, if the calls of the algorithms of
Proposition 39.3 and Theorem 39.6 are seen at the levels of the two parts. -/
@[expose] def _root_.QL.Sharp.Circuits.ShownInRounds [Lagrange.Program] (𝒞 : Circuits) {H R : S.Query → Type}
    (ρ : Rounds S H R) (q : S.Query) (u : Alg Five.circuitSig (S.Answer q)) : Prop :=
  ∀ B B' D, (∀ q l o, (𝒞.hull q).Shown (display B) l o → (Five.calls.hull q).Shown (.onMachine D) l o) →
    (∀ q l o, (𝒞.any q).Shown (display B') l o → (Five.calls.any q).Shown (.onMachine D) l o) →
    ∀ l r, ShownThen (ρ.pre q) (ρ.rounds q) B B' l (some r) → u.Shown (.onMachine D) l (some (ρ.join q r))

section
variable [Lagrange.Program] {𝒞 : Circuits} (h : 𝒞.Good) {ι K : Type} {α : ι → Type} [Enc K] [Enc.Injective K]
  [∀ i, Enc (α i)] {x : ∀ i, α i} (key : ι → K) {H R : S.Query → Type} [∀ q, Enc (H q)] [∀ q, Enc (R q)]
  {ρ : Rounds S H R} {M' W' : S.Query → ℝ} {n : S.Query → ℕ}
  (solves : 𝒯.SolvesInRounds ρ M W n M' W') {v : ι → BinaryTree} (ready : Program.Ready x v) {q : ι → S.Query}
  (hq : PolyT ((Ctx.given x).on v) fun i => InterfaceCode.q (q i)) (valid : ∀ i, 𝒯.Valid (q i)) {N s N' s' : ι → ℝ}
  (hM : Gauge ((Ctx.given x).on v) (fun i => M (q i)) N (Eq on key))
  (hW : Gauge ((Ctx.given x).on v) (fun i => W (q i)) s (Eq on key))
  (hM' : Gauge ((Ctx.given x).on v) (fun i => M' (q i)) N' (Eq on key))
  (hW' : Gauge ((Ctx.given x).on v) (fun i => W' (q i)) s' (Eq on key))
  (le : ∀ i, s' i ≤ s i ∧ s i ≤ N i ∧ s' i ≤ N' i)
  (hn : Poly ((Ctx.given x).on v) fun i => n (q i)) {γ : ι → Type} [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)]
  {w : ∀ i, R (q i) → List (γ i)} (hw : Poly (((Ctx.given x).on v).ext _ fun i => ρ.Result (q i)) fun p => w p.1 p.2.1)
  {output : ∀ i, List (γ i) → S.Answer (q i)} (join : ∀ i r, output i (r.flatMap (w i)) = ρ.join _ r)
  {u : ∀ i, Alg Five.circuitSig (S.Answer (q i))}
include solves ready hq valid hM hW hM' hW' le hn hw join

open Program in
omit [Lagrange.Program] in
/-- ONE program writes the lists `w i y` for the results `y` of the rounds as one list, if the levels of the two parts
are in the books. -/
private theorem solvesInRounds_of (booked : ∀ {Λ Λ'}, let ps (p : WrittenInput x) := [p.1.2.length]
      Levels (Eq on fun p => (ps p, enc (key p.1.1))) Λ ∧ Levels (Eq on fun p => (ps p, enc (key p.1.1))) Λ' →
      ∃ (books : Books) (n : _) (read : _), ∀ p, ∃ B B', Sees B (Λ p) ∧ Sees B' (Λ' p) ∧ ∀ l r,
        ShownThen (ρ.pre (q p.1.1)) (ρ.rounds (q p.1.1)) B B' l (some r) → (u p.1.1).Shown (.onInputs Five.circuits
          (m := n) read ((books (ps p) (enc (key p.1.1))).1 ∘ Five.kind)) l (some (ρ.join _ r))) :
    ∃ᵈ (P : Source₂) (C₀ : ℕ), ∃ books, ∀ C ≥ C₀, ∀ i, Five.SolvesAs P.prog books (key i) (x i) (u i) (output i)
      ((N i + (n (q i) + 1) * N' i) * · ^ C) (s i * · ^ C) (𝒯.eps (q i)) (𝒯.Ok (q i))
      fun a => 𝒯.Ok (q i) a ∧ 𝒯.Good (q i) a := by
  obtain ⟨_, o, start, given, gauge⟩ := ready
  have blind {M N} (h : Gauge ((Ctx.given x).on v) M N (Eq on key)) :=
    gauge (key := fun i => enc (key i)) (h.apart fun _ _ e => Enc.Injective.inj e)
  obtain ⟨P, C₀, Λ, Λ', levels, H⟩ := o.inRounds start (fun _ _ => congrArg Prod.fst) solves (hq.le given)
    (fun _ => valid _) (blind hM) (blind hW) (blind hM') (blind hW') (fun _ => le _) (hn.le given)
    (w := fun p y => (w p.1.1 y).flatMap Machine.mark)
    ((hw.le (given.ext.cut .var (·.2.2))).list_flatMap (.cons (.const true) (.val_prefixCode .var))) (lead := [true])
    (by simp) (fun _ => unique_objectCode rfl) (value := fun p r => r.flatMap (w p.1.1)) fun _ _ => by
      simp [bitsOf_list, List.flatMap_assoc, List.replicate_succ]
  obtain ⟨books, n, read, found⟩ := booked levels
  refine ⟨P, C₀, books, fun C hC i _ input ⟨rfl, given⟩ => ?_⟩
  obtain ⟨runs, achieves⟩ := H ⟨(i, input), rfl, given⟩
  obtain ⟨B, B', sees, sees', shown⟩ := found ⟨(i, input), rfl, given⟩
  have sure r (out : (ρ.results (q i)).Out runLaws.ans r) := solves.implements.sure _ (valid i) _ ⟨r, out, rfl⟩
  refine ⟨⟨n, read, (runs B B' sees sees').mono fun l _ ⟨r, run, e⟩ => e ▸ (join i r ▸ shown l r run :)⟩,
    (achieves C hC).mono le_rfl le_rfl fun _ below => succeeds_of_below (L := runLaws)
      (t := (ρ.results (q i)).bind fun r => .pure (r.flatMap (w i))) (below.of_wp_le fun _ => le_rfl)
      (mod_cast solves.eps _ (valid i)) (Sure.bind sure fun r ok => .pure ((join i r).symm ▸ ok)) ?_⟩
  exact (prob_mono (t := ρ.results (q i)) fun r out bad good => bad ((join i r).symm ▸ ⟨sure r out, good⟩)).trans
    (solves.implements.prob _ (valid i))

include h

/-- ONE program for a task that is solved in rounds. -/
theorem _root_.QL.Sharp.Circuits.Good.solvesInRounds (shown : ∀ i, 𝒞.ShownInRounds ρ (q i) (u i)) :
    ∃ᵈ (P : Source₂) (C₀ : ℕ), ∃ books, ∀ C ≥ C₀, ∀ i, Five.SolvesAs P.prog books (key i) (x i) (u i) (output i)
      ((N i + (n (q i) + 1) * N' i) * · ^ C) (s i * · ^ C) (𝒯.eps (q i)) (𝒯.Ok (q i))
      fun a => 𝒯.Ok (q i) a ∧ 𝒯.Good (q i) a :=
  solvesInRounds_of key solves ready hq valid hM hW hM' hW' le hn hw join fun levels =>
    have ⟨books, n, read, found⟩ := h.exists_books_then levels
    ⟨books, n, read, fun p => have ⟨B, B', sees, sees', hull, any⟩ := found p
      ⟨B, B', sees, sees', shown _ B B' _ hull any⟩⟩

/-- The same if the rounds run no circuit. -/
theorem _root_.QL.Sharp.Circuits.Good.solvesInQuietRounds (quiet : ∀ q x j, (ρ.round q x j).Asks ⊤ ⊥)
    (shown : ∀ i B l a, (ρ.alg (q i)).Shown (display B) l (some a) → ((u i).subst 𝒞.run).Shown (display B) l (some a)) :
    ∃ᵈ (P : Source₂) (C₀ : ℕ), ∃ books, ∀ C ≥ C₀, ∀ i, Five.SolvesAs P.prog books (key i) (x i) (u i) (output i)
      ((N i + (n (q i) + 1) * N' i) * · ^ C) (s i * · ^ C) (𝒯.eps (q i)) (𝒯.Ok (q i))
      fun a => 𝒯.Ok (q i) a ∧ 𝒯.Good (q i) a :=
  solvesInRounds_of key solves ready hq valid hM hW hM' hW' le hn hw join fun levels =>
    have ⟨books, n, read, found⟩ := exists_books_by_kind h.answersOn fun _ => levels.1
    ⟨books, n, read, fun p => have ⟨B, sees, seen⟩ := found p _
      ⟨B, _, sees, sees_streams.mono, fun _ _ run =>
        seen (fun _ _ => subset_rfl) (shown _ B _ _ (Rounds.shown_of_quiet (quiet _) run))⟩⟩

end

/-- The bounds `T_k(m, β)` and `T₁(m, β)`. -/
theorem gauges_front {Γ : Ctx} {k m : Γ.ι → ℕ} (hk : PolyU Γ k) (hm : PolyU Γ m) (pos : ∀ i, 1 ≤ k i ∧ 1 ≤ m i) {same}
    (blind : Indifferent same fun i => (k i, m i)) :
    Gauge Γ (fun i => T 0 (k i) (m i) 1) (fun i => front (k i) (m i)) same ∧
      Gauge Γ (fun i => T 0 1 (m i) 1) (fun i => front 1 (m i)) same ∧ ∀ i, front 1 (m i) ≤ front (k i) (m i) :=
  ⟨gauge_front hk hm pos _ blind, gauge_front (.un_const 1) hm (fun i => ⟨le_rfl, (pos i).2⟩) _
    (blind.comp fun x => (1, x.2)), fun i => front_le (pos i).1⟩

end QL.Iso
