/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Device.Basic
import Crypto.Words.Memory
public import QL.Machine.Runs.Average
import Crypto.Machine.Width

/-! # From the handler to the computation of the program, and to its runs on the trusted machine -/

public section

namespace QL.Machine

open Crypto Crypto.Comp Crypto.Quantum ITree Tape
open QL.BinaryTree hiding id
open scoped ENNReal

variable {Ω β : Type} {ar : Arity Ω Empty} {S : Interface} [InterfaceCode S]

/-- On every path `f` is at most `x`. -/
@[expose] def Surely (f : β → ℝ≥0∞) (t : Comp ar.qsig β) (x : ℝ≥0∞) : Prop := ∀ es b, t.Path es b → f b ≤ x

/-- Wherever the `w` qubits lie and whatever their state, the mean of `f` is at most `x`. -/
@[expose] def OnAverage (K : OracleLaw ar) (w : ℕ) (f : β → Transcript ar → ℝ≥0∞) (t : Comp ar.qsig β)
    (x : Transcript ar → ℝ≥0∞) : Prop :=
  ∀ top ρ, IsPlacement w top ρ → ∀ (ψ : Ket top) y, worth K (rename ρ t) f y ψ ≤ x y

/-- What a device answers: `any` in every case, and with means bounded by `mean K` if the oracles follow `K`. -/
structure Service (ar : Arity Ω Empty) (S : Interface) : Type where
  any : AllowedAnswers S
  mean : OracleLaw ar → FnT S (Transcript ar)

variable (σ : Service ar S)

/-- The handler renders the service on `w` wires and takes at most `k` rows. -/
structure Service.RenderedBy {M : ℕ} {Γ Q} (H : Handler ar.qsig M Γ Q) (r : Γ.Val) (w k : ℕ) : Prop where
  any : ∀ {β : Type} (f : β → ℝ≥0∞), Handles H r k (Surely f) (onValues ((Laws.on σ.any).fn 0))
  mean : ∀ K {β : Type} (f : β → Transcript ar → ℝ≥0∞), Handles H r k (OnAverage K w f) (onValues (σ.mean K))

/-- On `w` qubits and `A` more, the computation `t` makes `n` rounds from `(v, k)` and returns the words of the result,
or zero. -/
structure Obeys {B : ℕ} (w A n : ℕ) (v k : BinaryTree) (t : Comp ar.qsig (Fin B → Word)) : Prop where
  isScoped : t.Scoped w
  total : t.Total
  fits : t.QubitsWithin (w + A : ℕ) w
  any : ∀ f, Surely f t (value ((Laws.on σ.any).fn 0) (fun y => f (outWords B y)) (f fun _ => 0) n v k)
  mean : ∀ K f, OnAverage K w f t (value (σ.mean K) (fun y => f (outWords B y)) (f fun _ => 0) n v k)

variable {σ}

theorem Surely.done {f : β → ℝ≥0∞} {b : β} : Surely (ar := ar) f (.done b) (f b) := by
  rintro _ _ ⟨⟩; rfl

theorem OnAverage.done {K : OracleLaw ar} {w f} {b : β} : OnAverage K w f (.done b) (f b) := fun _ _ _ _ _ => le_rfl

/-- A run without the host is a classical computation, whatever the device. -/
theorem Device.den_of_steps {D : Device Ω} {c y : BinaryTree} {Λ : ℕ}
    (room : low.eval Λ + (3 * textSize c + 5) ≤ mid.eval Λ) {μ : ℕ → Word} {l : List Word}
    (hμ : ∀ i < low.eval Λ, μ i = l.getD i 0) (h : Steps (mid.eval Λ) (start (low.eval Λ) l) (c ⫶ nil) y nil)
    (quiet : D.Quiet := by rfl) :
    D.den c Λ μ = .done (outWords _ y) := by
  have := rel_den (D := D) (R := fun t o => ∀ x ∈ o, t = .done x) (halt := fun y => some (outWords (mid.eval Λ) y))
    (stop := none) (host := fun _ _ => none) (κ := .done) (fun _ _ _ _ _ _ _ _ _ => nofun) room
    (fun _ _ e => congrArg _ (Option.some.inj e)) nofun hμ quiet
  exact bind_done (D.den c Λ μ) ▸ this _ (rounds_of_steps h)

variable [DecidableEq Ω]

variable (ar) in
/-- The program halts within `N` steps and never holds more than `s` qubits. -/
structure Keeps (P : Prog Ω Empty) (ps : List ℕ) (input : List Word) (N s : ℕ) : Prop where
  qubits : QubitsWith ar P ps input s
  halts : ∀ T, N ≤ T → Ceases ar P ps T input

theorem Keeps.mono {P ps input N s N' s'} (h : Keeps ar P ps input N s) (hN : N ≤ N') (hs : s ≤ s') :
    Keeps ar P ps input N' s' :=
  ⟨fun O f r hr => (h.qubits O f r hr).trans (by exact_mod_cast hs), fun T hT => h.halts T (hN.trans hT)⟩

/-- The output of a program that halts with probability one has a law. -/
theorem exists_law_avg {P : Prog Ω Empty} {ps T input} {K : OracleLaw ar} {m : ℕ}
    (halts : (K.avg (m := m) P ps T input fun _ => 1) = 1) :
    ∃ ν : PMF (BitVec m), ∀ g : BitVec m → ℝ≥0∞, (K.avg P ps T input fun r => g r.out) = ∑' y, ν y * g y := by
  let mass (y : BitVec m) := K.avg P ps T input fun r : RunOutcome ar m => if r.out = y then 1 else 0
  have sum (g : BitVec m → ℝ≥0∞) : (K.avg P ps T input fun r => g r.out) = ∑' y, mass y * g y := by
    have one (y) : mass y = _ := avg_eq_timely fun r _ _ _ => if r = y then 1 else 0
    rw [avg_eq_timely fun r _ _ _ => g r, tsum_fintype]
    simp only [one, mul_comm _ (g _), ← worth_mul, ← worth_sum]
    congr with l x
    split <;> simp
  exact ⟨⟨mass, ENNReal.summable.hasSum_iff.2 (by simpa [halts] using (sum 1).symm)⟩, sum⟩

theorem exists_law_out {P : Prog Ω Empty} {ps T input} (h : HaltsWith ar P ps T input) (K : OracleLaw ar) (m : ℕ) :
    ∃ ν : PMF (BitVec m), ∀ g : BitVec m → ℝ≥0∞, (K.mean P ps T input fun r => g r.out) = ∑' y, ν y * g y := by
  simpa only [OracleLaw.mean_eq_avg h.1] using exists_law_avg (avg_const h.2 1)

/-- What fails only in two events of probability zero has probability one. -/
theorem prob_eq_one {P : Prog Ω Empty} {ps T input m} (h : HaltsWith ar P ps T input) {K : OracleLaw ar}
    {A B C : RunOutcome ar m → Prop} (hB : K.prob P ps T input B = 0) (hC : K.prob P ps T input C = 0)
    (imp : ∀ r, ¬B r → ¬C r → A r) : K.prob P ps T input A = 1 := by
  refine (mean_le fun _ => by split <;> simp).antisymm ((mean_const (K := K) (m := m) h 1).ge.trans ?_)
  refine le_trans (OracleLaw.mean_mono fun r => ?_) (OracleLaw.mean_add_le.trans ((add_le_add_right
    (OracleLaw.mean_add_le.trans_eq ((congrArg₂ (· + ·) hB hC).trans (add_zero 0))) _).trans_eq (add_zero _)))
  by_cases B r <;> by_cases C r <;> simp [*, imp r, le_add_left]

/-- The program makes the computation `t`, of `B` words. -/
structure Makes (P : Prog Ω Empty) (ps : List ℕ) (input : List Word) (N s : ℕ) {B : ℕ}
    (t : Comp ar.qsig (Fin B → Word)) : Prop extends Keeps ar P ps input N s where
  output : ∀ T, N ≤ T → P.outputWords ar.qsig ps 0 T B input = t

theorem Makes.of_code {code : Asm.Code Ω Empty} {ps input} {N s B : ℕ} {F} {t : Comp ar.qsig (Fin B → Word)}
    (hps : ps.length ≤ 4) (fits : t.QubitsWithin s 0) (h : code.Runs ar.qsig ar.prices F 0 (.start ps input) t
      fun x D k => x = D.words B ∧ code.overhead + k + (ps.map Prog.wt).sum ≤ N) :
    Makes code.assemble ps input N s t := by
  replace h := (Asm.decode_start hps input).symm ▸ h
  have run := Asm.Code.runs_assemble (N := N) rfl (h.mono fun _ _ _ h => ⟨h.1, le_of_add_le_left h.2⟩)
  have text := code.overhead_eq
  have within : code.assemble.Within ar ps 0 N (· = input) :=
    Prog.within_of_runs (fun _ e => e ▸ h.assemble) fun _ _ _ _ _ _ path ⟨_, h, hk, _⟩ => by
      have calls := (path_weigh.1 path).2
      omega
  exact ⟨⟨qubitsWith_iff.2 (run.qubitsWithin fits), fun T hT O => within.mono hT O nofun input rfl⟩,
    fun _ => run.map_tree_eq⟩

variable (σ) in
/-- Told `ps`, on `input`, the program makes `n` rounds from `(v, k)` and returns up to `n` words of the result, or
zero. -/
structure Plays (P : Prog Ω Empty) (ps : List ℕ) (input : List Word) (N s n : ℕ) (v k : BinaryTree) : Prop
    extends Keeps ar P ps input N s where
  any : ∀ T m, N ≤ T → m ≤ 64 * n → ∀ O : Oracle ar, ∀ r ∈ runsWith P ps T input O m, ∀ f : BitVec m → ℝ≥0∞,
    f r.out ≤ value ((Laws.on σ.any).fn 0) (fun y => f (outBits m y)) (f 0) n v k
  mean : ∀ T m, N ≤ T → m ≤ 64 * n → ∀ K (f : BitVec m → Transcript ar → ℝ≥0∞),
    (K.avg P ps T input fun r => f r.out r.side) ≤ value (σ.mean K) (fun y => f (outBits m y)) (f 0) n v k []

theorem isPlacement_place {w₀ w : ℕ} (h : w₀ ≤ w) : IsPlacement w₀ w (placement id w₀ w) :=
  isPlacement_placement (win := id) (fun _ _ _ _ => id) fun _ lt => lt.trans_le h

theorem Makes.plays {P ps input} {N s A n : ℕ} {v k} {t : Comp ar.qsig (Fin n → Word)}
    (h : Makes P ps input N s t) (ht : Obeys σ 0 A n v k t) :
    Plays σ P ps input N s n v k := by
  have output {T m} (hT : N ≤ T) (hm : m ≤ 64 * n) :
      P.output ar.qsig ps 0 T input m = t.map (bitsOfWords m) := by
    rw [← h.output T hT, Prog.map_outputWords (by rw [words_eq]; omega)]
  refine ⟨h.toKeeps, fun T m hT hm O r hr f => ?_, fun T m hT hm K f => ?_⟩
  · have halted : r.halted := by
      obtain ⟨r, mem, rfl⟩ := List.mem_map.1 hr
      exact (h.halts T hT O _ (List.mem_map_of_mem mem)).1
    obtain ⟨es, l, p, out, -⟩ := path_of_halted hr halted
    have path : (P.output ar.qsig ps 0 T input m).Path es r.out := path_map.2 ⟨l, p, out⟩
    obtain ⟨x, p, e⟩ := path_map.1 (output hT hm ▸ path)
    simpa [← e, bitsOfWords_outWords hm] using ht.any (fun x => f (bitsOfWords m x)) _ x p
  · rw [avg_output (h.halts T hT).timely, output hT hm, worth_map]
    simpa [bitsOfWords_outWords hm] using ht.mean K (fun x => f (bitsOfWords m x)) 0 id (isPlacement_id 0) _ []

end QL.Machine
