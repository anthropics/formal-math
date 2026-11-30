/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Program
public import Crypto.Lang.Sound
public import Crypto.Lang.Program.LayoutSound
public import Crypto.Lang.Program.Told
import Crypto.Asm.Sound
import Crypto.Asm.Lift

/-! # Whole programs compute their meaning within their bounds -/

namespace Crypto

open Asm ITree Crypto.Comp Lang
open Prog (Store)

variable {Ω Ξ : Type}

namespace Lang

section

variable {Θ : QSig Ω Ξ} {n m : ℕ} {R W : Ctx} {Q : List Shape} {room : ℕ∞} {L : Layout n R W room}

/-- The code `c` runs between the layout and the return; the registers `1` to `4` are kept if `c` keeps them. -/
public theorem Layout.runs_wrap {o stack wd : ℕ} {A : Set ℕ} {h : ℕ∞} {C : Store} {c : Code Ω Ξ}
    {p} {x : Src R W (.vec m)} {α : Type} {s : Comp Θ α} {state : α → W.Val} {P : α → Store → ℕ → Prop}
    (hn : C.aregs 1 = n) (hQ : Q.length ≤ 1) (hw : numQubits Q ≤ wd) (hc : ∀ D, Agree (temps 0 5) C D →
      L.Ready o Q stack wd D (L.readR (memFrom o C.mem)) (L.readW (memFrom o C.mem)) →
        c.Runs Θ p (inMemory A h) wd D s fun a D' k =>
          L.Ready o Q stack wd D' (L.readR (memFrom o C.mem)) (state a) ∧ P a D' k)
    (fits : stack ≤ room := by exact le_top) :
    (L.wrap o Q c x).Runs Θ p (inMemory A h) wd C s fun a D k =>
      x.get (L.readR (memFrom o C.mem)) (state a) (state a) = D.words m ∧
        ∃ D' k', P a D' k' ∧ k ≤ L.wrapCost o Q x + k' ∧ ∀ r < 5, r ≠ 0 → D.aregs r = D'.aregs r := by
  obtain ⟨D, load, ready⟩ := L.exec o stack hn hQ hw fits
  refine load.runs (le_inMemory nofun bot_le) fun k hk => .seq_done ((hc D load.agree ready).mono ?_)
  rintro a D' k' ⟨ready', after⟩
  obtain ⟨F, ret, hx, -⟩ := x.exec_ret ready'.models
  refine ret.runs (le_inMemory (fun _ => by simp) bot_le) fun j hj => .skip ⟨hx, D', k', after, ?_, ?_⟩
  · simp only [wrapCost, cost]; omega
  · exact fun r low pos => ret.agree.aregs r fun written =>
      ready'.params r low pos (Env.temps_subset_writes (by simpa [pos] using written))

public theorem Layout.Ready.told {o stack wd i : ℕ} {s : List ℕ} {C : Store} {r : R.Val} {w : W.Val}
    (h : L.Ready o Q stack wd C r w) (stand : Stand C i s) (low : 0 < i ∧ i + s.length ≤ 5) :
    ((L.env o Q).told i s.length).Models C stack (L.bounds o Q) wd Q (toldVal s r) w :=
  h.models.told stand fun j hj => h.params _ (by omega) (by omega)

/-- A statement run in a laid-out store; it may read the numbers `s` that stand in registers. -/
public theorem Layout.Ready.runs_told {o stack wd i : ℕ} {s : List ℕ} {A : Set ℕ} {h : ℕ∞}
    {C : Store} {r : R.Val} {w : W.Val} (ready : L.Ready o Q stack wd C r w) (stand : Stand C i s)
    (low : 0 < i ∧ i + s.length ≤ 5) (S : Stmt Θ (toldCtx s R) W Q) (hs : S.stack ≤ stack)
    (hA : L.workspace o stack ⊆ A) (hh : S.hosted ≤ h) (p) :
    (S.code ((L.env o Q).told i s.length)).Runs Θ p (inMemory A h) wd C
      (Comp.place id (numQubits Q) wd (⟦S⟧ (toldVal s r) w)) fun w' D k =>
        (L.Ready o Q stack wd D r w' ∧ k ≤ S.cost p ((L.env o Q).told i s.length) (L.bounds o Q)) ∧
          ∀ a < 5, a ≠ 0 → D.aregs a = C.aregs a := by
  have := S.realizes _ _ p _ _ _ _ ((ready.told stand low).mono hs)
  rw [Comp.place, ready.window] at this
  refine this.use (le_inMemory (fun a ha => hA (ready.mem a (Env.writes_mono hs ha))) hh) fun _ D _ hD e => ?_
  replace e := e.mono (Env.writes_mono hs)
  exact ⟨⟨ready.step e hD.1, hD.2⟩, fun a ha h₀ => e.aregs a (ready.params a ha h₀)⟩

public theorem Layout.Ready.runs {o stack wd : ℕ} {A : Set ℕ} {h : ℕ∞} {C : Store} {r : R.Val}
    {w : W.Val} (ready : L.Ready o Q stack wd C r w) (S : Stmt Θ R W Q) (hs : S.stack ≤ stack)
    (hA : L.workspace o stack ⊆ A) (hh : S.hosted ≤ h) (p) :
    (S.code (L.env o Q)).Runs Θ p (inMemory A h) wd C (Comp.place id (numQubits Q) wd (⟦S⟧ r w))
      fun w' D k => (L.Ready o Q stack wd D r w' ∧ k ≤ S.cost p (L.env o Q) (L.bounds o Q)) ∧
        ∀ a < 5, a ≠ 0 → D.aregs a = C.aregs a :=
  ready.runs_told (i := 1) (s := []) nofun (by decide) S hs hA hh p

/-- The level stays in its register, so that further code can follow. -/
public theorem Main.runs (M : Main Θ n Q m) {wd : ℕ} {C : Store} (hn : C.aregs 1 = n) (hQ : Q.length ≤ 1)
    (hw : numQubits Q ≤ wd) (p : Prices Ω Ξ) :
    M.code.Runs Θ p (inMemory (.Ico M.readOnly M.memory) M.body.hosted) wd C
      (Comp.place id (numQubits Q) wd (M.den C.mem)) fun x D k => (x = D.words m ∧ k ≤ M.cost p) ∧ D.aregs 1 = n := by
  rw [Main.den, Comp.place, Comp.rename_map, ← memFrom_zero C.mem]
  refine .map ((Layout.runs_wrap (state := id) (stack := M.body.stack) hn hQ hw
    (P := fun _ D k => k ≤ M.body.cost p (M.layout.env 0 Q) (M.layout.bounds 0 Q) ∧ D.aregs 1 = n)
    fun D load ready => ?_).mono ?_)
  · have inside : M.layout.workspace 0 M.body.stack ⊆ .Ico M.readOnly M.memory :=
      M.layout.workspace_eq .. ▸ Set.Ico_subset_Ico_left (Nat.le_add_left ..)
    exact (ready.runs M.body le_rfl inside le_rfl p).mono fun _ _ _ h =>
      ⟨h.1.1, h.1.2, (h.2 1 (by decide) nofun).trans ((load.aregs 1 (by simp)).trans hn)⟩
  · rintro _ _ _ ⟨result, _, _, ⟨steps, level⟩, all, kept⟩
    exact ⟨⟨result, all.trans (Nat.add_le_add_left steps _)⟩, (kept 1 (by decide) nofun).trans level⟩

end

namespace Program

variable {Θ : ℕ → QSig Ω Ξ} {m : ℕ → ℕ} {Q : ℕ → List Shape} (P : Program Θ Q m) (n : ℕ)

public theorem runs (p : Prices Ω Ξ) (input : List Word) :
    P.code.Runs (Θ n) p (inMemory (.Ico (P.main n).readOnly (P.main n).memory) (P.main n).body.hosted) (numQubits (Q n))
      (.start [n] input) ((P.main n).den (memOf input)) fun x D k => x = D.words (m n) ∧ k ≤ (P.main n).cost p := by
  simpa only [place, placement_id, rename_id, P.uniform, mem_start] using
    ((P.main n).runs (C := .start [n] input) rfl (P.wires n) le_rfl p).mono fun _ _ _ h => h.1

public theorem computes : P.prog.Computes (Θ n) [n] (numQubits (Q n)) (fun l => (P.main n).den (memOf l)) (P.time n) :=
  .count <| Code.computes_assemble (by simp) (fun _ => le_add_right (le_add_right (Nat.le_add_left ..))) fun p l _ =>
    (P.runs n p l).mono fun _ _ _ h => ⟨h.1, Nat.add_le_add_left h.2 _⟩

public theorem within [DecidableEq Ω] [DecidableEq Ξ] {ar : ℕ → Arity Ω Ξ} (P : Program (fun n => (ar n).qsig) Q m)
    (n : ℕ) : P.prog.Within (ar n) [n] (numQubits (Q n)) (P.time n (ar n).prices) :=
  Code.within_assemble (by simp) fun l _ => (P.runs n _ l).mono fun _ _ _ h => h.2

end Program

end Lang

end Crypto
