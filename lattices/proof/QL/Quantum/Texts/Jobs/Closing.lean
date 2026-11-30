/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Device.Source
public import QL.Quantum.Ops.Jobs
public import QL.Quantum.Player.Jobs.Host
import QL.Quantum.Player.Jobs.Text

/-! # From an algorithm that runs circuits to a program of the trusted machine

A quantum algorithm (P01 Definition A.8) is an `Alg circSig`: it constructs circuits, runs them on fresh qubits and uses
the outcomes. -/

public section

/-! ## The device that runs circuits given as lists of gates -/

namespace QL.Machine

open Crypto Crypto.Lang

/-- The device that runs circuits given as lists of gates. -/
@[expose] def gateDevice : Device Empty where
  ar _ := .empty
  H := host
  prices _ := Subsingleton.elim ..
  uniform := by exact code_host
  light := by exact fun T K hL hM hR hx => (Tame.handler hL hM hR hx (by kernel_rfl)).light T K
  short := by exact short_host

/-- The same with the recorder. -/
abbrev gateNoting : Device (Adjoin Empty) := gateDevice.noting true

end QL.Machine

/-! ## From an algorithm that runs circuits to a program of the trusted machine -/

namespace QL

open QL.BinaryTree Alg Machine Crypto Crypto.Lang
open scoped ENNReal

namespace Machine

private theorem renderedBy_host {L M R T K B : ℕ} (hB : B ≤ R) : (sampling circLaws circAns (Job.Fits B)).RenderedBy
    (host L M R T K) ((), (), (), (), ()) 0 (400 * R + 400) := by
  have rows : hostRows R ≤ 400 * R + 400 := by unfold hostRows; omega
  refine sampling_renderedBy den_host (fun J p o m g hm hp room _ y path => ?_) fun J p o m g hJ hm hp room => ?_
  · obtain ⟨l, g', len, hm', ext, ho⟩ := (host_all hm hp (by omega) o).path path
    exact ⟨l, g', by simpa [circAns, InterfaceCode.q, Job.raw] using len, hm', ext.mono rows, enc_bits l ▸ ho⟩
  · obtain ⟨c, y, l, acts, res, law⟩ := host_acts (Θ := noOracle) (F := nofun) (hJ.mono hB) hm hp (by omega) o
    refine ⟨_, inferInstance, c, y, l, J.law, rfl, acts, fun z => ?_, fun f => (law f).ge⟩
    obtain ⟨g', hm', ext, ho⟩ := res z
    exact ⟨g', hm', ext.mono rows, enc_bits _ ▸ ho⟩

/-! ### Programs that are told parameters -/

/-- Told `ps`, the program runs `c` from `start L` for at least `B + L` rounds, on circuits that fit `B`, on every
input, within `N` steps and with `N` qubits. -/
@[expose] def PlaysAll (P : Prog Empty Empty) (ps : List ℕ) (c : BinaryTree) (L B N : ℕ) : Prop :=
  ∃ n, B + L ≤ n ∧ ∀ input,
    Plays (sampling circLaws circAns (Job.Fits B)) P ps input N N n (start L input) (c ⫶ nil) ∧
      gateDevice.Noted true P ps input L n input c

/-- The program that computes its level `L` by `e` and runs `c₀` for at least `roundsAt a L` rounds. -/
@[expose]
def progPar (c₀ : BinaryTree) (a : ℕ × ℕ) (e : Par) : Prog Empty Empty := silence (gateNoting.parCode c₀ a e).assemble

theorem plays_par (c₀ : BinaryTree) (a : ℕ × ℕ) {c s L N : ℕ} {e : Par} {ps : List ℕ} (hps : Informed ps (L + c + 2))
    (hL : e.eval (Par.params ps) = L) (hT : e.Below (Par.params ps) (L + c + 2)) (hs : e.size ≤ s)
    (hN : timeCoef (textSize c₀) a s c * timeAt a L ≤ N) : PlaysAll (progPar c₀ a e) ps c₀ L (roundsAt a L) N :=
  have ⟨_, hn, plays⟩ := gateDevice.plays_par true hps hL hT hs hN
    fun _ _ _ _ hR => renderedBy_host ((Nat.le_add_right ..).trans hR)
  ⟨_, hn, plays⟩

/-- The program that is told `n` and `κ`. -/
theorem plays_two (c₀ : BinaryTree) (a : ℕ × ℕ) (K d c n κ : ℕ) {N : ℕ}
    (hN : timeCoef (textSize c₀) a (8 * (K.size + d.size + c.size) + 90) c * timeAt a (level K d c n κ) ≤ N) :
    PlaysAll (progPar c₀ a (.level K d c)) [n, κ] c₀ (level K d c n κ) (roundsAt a (level K d c n κ)) N :=
  have pair := (add_le_join n κ).trans (le_join_right (K * (n + κ + 2) ^ d * 2 ^ (c * n.log2 ^ 2)) _)
  plays_par c₀ a ⟨by simp, by simp only [level, List.forall_mem_cons]; simp; omega⟩ (Par.eval_level ..)
    (Par.below_level ..) (Par.size_level ..) hN

section
variable {ι : Type} {L E : ι → ℕ} {input : ι → List Word}

/-- The code follows `t` at the level `L` for `roundsAt a L` rounds, and the circuits are not larger than that. -/
@[expose] def FollowsCirc (c : BinaryTree) (a : ℕ × ℕ) (input : List Word) (L E : ℕ) (t : Alg circSig (List Bool)) :
    Prop :=
  Follows circLaws.ans c input L E (roundsAt a L) t ∧ t.Asks circLaws.ans fun J => J.raw.size ≤ roundsAt a L

theorem _root_.QL.Feas.exists_code {t : ι → Alg circSig (List Bool)} (h : Feas (top L input) (fun _ => circLaws.ans) t)
    (hE : PBd (top L input) E) : ∃ᵈ (c : BinaryTree) (a : ℕ × ℕ), ∀ i, FollowsCirc c a (input i) (L i) (E i) (t i) :=
  h.exists_follows hE

end

theorem FollowsCirc.carries {c : BinaryTree} {a : ℕ × ℕ} {input : List Word} {L E N : ℕ} {P : Prog Empty Empty}
    {ps : List ℕ} {t : Alg circSig (List Bool)} (h : FollowsCirc c a input L E t)
    (hP : PlaysAll P ps (hosted c) L (roundsAt a L) N) (wf : t.Asks circLaws.ans fun J => ∀ g ∈ J.gates, g.WF) :
    Carries circLaws circAns circLaws.ans P ps input L E N N t :=
  have ⟨_, _, hP⟩ := hP
  h.1.carries Job.raw_injective (fun _ _ => id) (fun J o => (Job.fits_size (wf J o)).mono (h.2 J o)) (by omega)
    (by omega) (hP input).1

end Machine

end QL
