/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Runs.Partial
public import QL.Machine.Value.Calls
public import Crypto.Machine.Host
import Crypto.Machine.Host.Lodged
import Crypto.Machine.Paths
import Crypto.Words.Memory
public import QL.Text.Alg.Semantics.Rules

/-! # The call of a guest; neither the guest nor the handlers need halt

The run of the host is worth at most what the run of the guest is worth under a valuation of its calls that covers the
runs of the handlers. -/

public section

open scoped ENNReal

namespace QL.Tape

open Crypto Crypto.Comp ITree
open Prog (Store Control Embedding Visit)

variable {Ω Ω' Ξ Ξ' ω ω' : Type} {W : Watch} [Fintype Ω'] {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Ξ'}
  {h : Ω' → Prog Ω Ξ} {hq : Ξ' → Binding Ω Ξ Ξ} {P : Prog Ω Ξ} {w pc v ℓ n k : ℕ}
  {V : FnT (effSig Θ) ω} {E : FnT (callSig Θ') ω'} {τ τ' : ℝ≥0∞} {S : ω' → Store → ω → Prop}
  {φ : ω' → ℝ≥0∞} {M own guest : ℕ∞} {post : Store → ω → ℝ≥0∞} {X : Store → ω' → ℝ≥0∞}

variable (w V E τ τ' S φ own) in
/-- The handlers, which find the query at `a`, do what `E` says of the calls. `S` ties the state of `E` to the store of
the host and to the state of `V`; the handlers work in `own` words. A step costs the host `τ` and the guest `τ'`; the
difference and the savings `φ` pay for the handlers. A call of a name that is handed on is one of the host's name `o₀`,
on the store `C` of the guest. -/
structure BindingsBounded [Watch] (b : Ω' → Binding Ω Ξ Ω) (a : ℕ) : Prop where
  le : τ ≤ τ'
  code : ∀ o Q, b o = .code Q → ∀ q ν D μ (Y : BitVec (Θ'.outW o) → ω' → ℝ≥0∞), S ν D μ → ∃ B,
    Goes V τ (fun D' μ' => τ + ⨅ (ν') (_ : S ν' D' μ'), φ ν' + Y (D'.result _) ν') own w Q (D.write a (toWords q)) μ
      B ∧ τ * Θ'.callSteps (.inl o) + B ≤ φ ν + (τ' * Θ'.callSteps (.inl o) + E ⟨o, q⟩ Y ν)
  same : ∀ o o₀, b o = .same o₀ → ∀ ν D μ (C : Store) i (Y : Store → ω' → ℝ≥0∞), S ν D μ →
    τ * Θ.callSteps (.inl o₀) + V ⟨.call o₀, readBits C.mem i _⟩
      (fun y μ' => ⨅ (ν') (_ : S ν' D μ'), φ ν' + Y (C.answered i (Θ.inW o₀) y) ν') μ ≤
    φ ν + (τ' * Θ'.callSteps (.inl o) + E ⟨o, readBits C.mem i _⟩ (fun y => Y (C.answered i (Θ'.inW o) y)) ν)

/-- What has been saved and `Y`, at the worst state of the guest that is tied to `D` and `μ`. -/
noncomputable abbrev tiedBy {σ : Type} (S : ω' → σ → ω → Prop) (φ Y : ω' → ℝ≥0∞) (D : σ) (μ : ω) : ℝ≥0∞ :=
  ⨅ (ν) (_ : S ν D μ), φ ν + Y ν

section Inside

variable {ar : Arity Ω' Ξ'} {E : FnT (callSig ar.qsig) ω'} {Y : Visit Ω Ξ Ω' Ξ'} {m : ℕ}

variable (W E τ τ' guest X m) in
/-- The value of the run of the guest, if its end is worth the return and `X`. -/
noncomputable abbrev guestValue : Control Ω' Ξ' Unit → ω' → ℝ≥0∞ :=
  runValue (W := W.foreign) (byCalls E) τ' (fun G ν => τ + X G ν) guest 0 m

variable (W w V E τ τ' S φ M own guest post X Y m) in
/-- From any state of the guest without qubits, the run of the host is worth at most that of the guest on the fuel
`m`. -/
def Covered : Prop :=
  ∀ ⦃c : Control Ω' Ξ' Unit⦄, c.Balanced → c.qubits = 0 → ∀ ⦃ν D μ⦄, S ν D μ → D.fp ≤ own →
    Upto V τ post M w (m + 1) ((Y.embed w ar D).control c) μ (φ ν + guestValue W τ τ' guest X E m c ν)

variable (hV : V.Good ⊤) (answers : BindingsBounded w V E τ τ' S φ own Y.h (Y.v + Y.ℓ + Y.n))
  (room : guest + own + (Prog.frameWords ar.inLen ar.outLen Y.v Y.ℓ Y.n + 2 : ℕ) ≤ M)
  (back : ∀ ν D μ (G : Store), S ν D μ → D.fp ≤ own → Upto V τ post M w k
    (.root Y.P (Y.pc + 1) id w (D.write (Y.v + Y.ℓ) (readWords G.mem (G.aregs 0) Y.n))) μ (φ ν + X G ν))
  (soon : k ≤ W.horizon) (plain : Y.k = 0)

omit [Fintype Ω'] in
private theorem le_of_room {x y z a : ℕ} (room : guest + own + (a + 2 : ℕ) ≤ M) (hx : x ≤ guest) (hy : y ≤ own)
    (le : z ≤ x + y + (a + 2)) : z ≤ M :=
  (Nat.cast_le.2 le).trans (by push_cast at room ⊢; exact le_trans (by gcongr) room)

/-! A transition of the guest from `c`, of at most `k'` steps. -/

section Step

variable {c : Control Ω' Ξ' Unit} {ν : ω'} {D : Store} {μ : ω} {j k' : ℕ}
  (ih : Covered W w V τ τ' S φ M own guest post X E Y m) (hn : c.Balanced)
  (few : c.qubits = 0) (rel : S ν D μ) (small : D.fp ≤ own)
  (fit : ((Y.embed w ar D).control c).fp ≤ M) (ok : Allowed ((Y.embed w ar D).control c))
  (cheap : (c.next ar.qsig 0).All fun _ r => r.2 ≤ k') (hj : j < m + 1 + 1)
include hV ih hn few rel small fit ok cheap hj

variable {o' r o} (hi : c.a.prog.at? c.a.pc = some (.call (.name o') r)) (e : c.a.names o' = .oracle o)
include hi e answers

/-- A call is handed on. -/
private theorem step_same {o₀} (same : Y.h o = .same o₀) :
    runValue V τ post M w j ((Y.embed w ar D).control c) μ ≤
      φ ν + (τ' * k' + val (byCalls E) (c.next ar.qsig 0) (fun r => guestValue W τ τ' guest X E m r.1) ν) := by
  rw [Control.next_of_some hi] at cheap ⊢
  simp only [Prog.nextInstr, e, Prog.nextCall] at cheap ⊢
  obtain _ | j := j
  · exact (runValue_zero (Prog.not_final_embed D _)).trans_le (by simp [fit])
  rw [runValue_succ (Prog.not_final_embed D _), Prog.next_same hn hi e same]
  refine (iInf_le_of_le fit <| iSup_le fun _ => iInf_le_of_le ok
    (iInf₂_le _ (.ask ⟨0⟩ fun _ => .done le_rfl))).trans (le_trans ?_
    ((answers.same o o₀ same ν D μ c.C _ (fun G => guestValue W τ τ' guest X E m (c.advance G)) rel).trans
      (by gcongr; exacts [(cheap.next 0).result, le_rfl])))
  refine add_le_add_right (hV.mono_apply ⟨.call o₀, _⟩ (fun y _ μ => le_iInf₂ fun ν' rel' => ?_) μ) _
  exact ih (hn.advance ..) few rel' small j (by omega)

omit small in
include room soon plain in
/-- A call is answered by code. -/
private theorem step_code (hm : m + 1 ≤ k) (sp : c.fp ≤ guest) {Q} (code : Y.h o = .code Q) :
    runValue V τ post M w j ((Y.embed w ar D).control c) μ ≤
      φ ν + (τ' * k' + val (byCalls E) (c.next ar.qsig 0) (fun r => guestValue W τ τ' guest X E m r.1) ν) := by
  have held : Y.held ar.qsig = 1 + Prog.frameWords ar.inLen ar.outLen Y.v Y.ℓ Y.n := by
    rw [Visit.held, plain, Nat.zero_add]
  rw [Control.next_of_some hi] at cheap ⊢
  simp only [Prog.nextInstr, e, Prog.nextCall] at cheap ⊢
  obtain ⟨B, run, paid⟩ := answers.code o Q code _ ν D μ
    (fun y => guestValue W τ τ' guest X E m
      (c.advance (c.C.answered (c.C.aregs r) (ar.qsig.inW o) y))) rel
  refine (Upto.silent hV (Prog.not_final_embed D _) fit (Prog.next_query hn hi e code)
    (.under hV (Prog.qubits_awaiting.trans (by rw [few, plain])) nofun ?_ (fun c' hc alone sp' μ i lt => ?_)
      Control.wellFormed_start (run (m + 1) ((Nat.cast_le.2 hm).trans soon))) ok j hj).trans
    (paid.trans (by gcongr; exacts [(cheap.next 0).result, le_rfl]))
  · grw [Prog.held_awaiting, held, ← room, Nat.cast_add, sp]
    exact le_of_eq (by push_cast; ring)
  · simp only [ENNReal.add_iInf]
    refine le_iInf₂ fun ν' rel' => ?_
    have later := ih (hn.advance (c.C.answered (c.C.aregs r) (ar.inLen o) (c'.C.result (ar.outLen o))) (c.a.pc + 1))
      few rel' ((Nat.cast_le.2 c'.fp_C_le).trans sp')
    refine (Upto.silent hV (Prog.not_final_awaiting c') (le_of_room room sp sp' ?_) (Prog.next_answer hn hc alone) later
      (allowed_of_none (Prog.at?_eq_none_iff.2 hc.2)) i (by omega)).trans_eq (by simp)
    rw [Embedding.fp_control, Prog.held_awaiting]
    omega

omit hi e in
/-- Any other transition is silent, and that of the host; nothing is claimed of effects on qubits. -/
private theorem step_moved (moved : (Y.embed w ar D).Moved c.qubits (c.next ar.qsig 0)
      (((Y.embed w ar D).control c).next Θ w)) :
    runValue V τ post M w j ((Y.embed w ar D).control c) μ ≤
      φ ν + (τ' * k' + val (byCalls E) (c.next ar.qsig 0) (fun r => guestValue W τ τ' guest X E m r.1) ν) := by
  have kept := hn.next (Θ := ar.qsig) (base := 0)
  generalize c.next _ 0 = t, e' : Control.next Θ w _ = t' at moved cheap kept
  cases moved with
  | silent same =>
    refine (Upto.silent_le hV (Prog.not_final_embed D c) fit e' cheap.result
      (ih kept.result (same ▸ few) rel small) ok j hj).trans ?_
    rw [add_left_comm]
    exact add_le_add_right (add_le_add_left (mul_le_mul_left answers.le _) _) _
  | _ => exact le_add_left (le_add_left le_top)

end Step

include hV answers room back soon plain in
private theorem covered (hm : m ≤ k) :
    Covered W w V τ τ' S φ M own guest post X E Y m := by
  have inf {p : Prop} {k c μ} {y : ℝ≥0∞} {z : p → ℝ≥0∞} (h : ∀ a, Upto V τ post M w k c μ (y + z a)) :
      Upto V τ post M w k c μ (y + ⨅ a, z a) := fun j hj => ENNReal.add_iInf ▸ le_iInf fun a => h a j hj
  induction m with
  | zero | succ m ih =>
    intro c hn few ν D μ rel small
    have space (sp : c.fp ≤ guest) : ((Y.embed w ar D).control c).fp ≤ M :=
      le_of_room room sp small (by rw [Visit.fp_embed, Visit.held, plain]; dsimp only; omega)
    rw [guestValue]
    by_cases hc : c.Final
    · rw [runValue_final hc]
      exact inf fun sp => ((back ν D μ c.C rel small).silent hV (Prog.not_final_embed D c) (space sp)
        (Prog.next_leave hn hc plain) (allowed_of_none (Prog.at?_eq_none_iff.2 hc.2))).mono (by omega)
          (by simp [add_left_comm])
    first
    | rw [runValue_zero hc]
      exact inf fun sp => .one (Prog.not_final_embed D c) (space sp)
    | rw [runValue_succ hc]
      refine inf fun sp j hj => ?_
      rw [iSup_pos (show Watched (W := W.foreign) c from fun _ => le_top)]
      simp only [ENNReal.add_iInf]
      refine le_iInf fun ok => le_iInf₂ fun k' cheap => ?_
      replace ok := ok.embed (E := Y.embed w ar D) nofun
      replace ih := ih (by omega)
      obtain (⟨hi, e⟩ | ⟨hi, e⟩) | moved := (Y.embed w ar D).moved_next (Θ := ar.qsig)
        (Θ₀ := Θ) (base := 0) (base₀ := w) (fun _ => by simp [Embedding.qubits, plain, add_comm]) hn hc
      · cases code : Y.h _
        exacts [step_code hV answers room soon plain ih hn few rel (space sp) ok cheap hj hi e hm sp code,
          step_same hV answers ih hn few rel small (space sp) ok cheap hj hi e code]
      · rw [Control.next_of_some hi]
        simp only [Prog.nextInstr, e, Prog.nextQCall]
        split <;> exact le_add_left (le_add_left le_top)
      · exact step_moved hV answers ih hn few rel small (space sp) ok cheap hj moved

end Inside

/-- The call of a guest `G` whose run is worth at most `B` if its end is worth the return and what the host does after
it. -/
theorem Upto.host [DecidableEq Ω'] [Fintype Ξ'] [DecidableEq Ξ'] {b : Ω' → Binding Ω Ξ Ω} {wid emb G fr r lv}
    {C : Store} {ν μ B} (hV : V.Good ⊤) (answers : BindingsBounded w V E τ τ' S φ own b (v + ℓ + n))
    (room : guest + own + (Prog.frameWords Θ'.inW Θ'.outW v ℓ n + 2 : ℕ) ≤ M)
    (back : ∀ ν D μ (G : Store), S ν D μ → D.fp ≤ own → Upto V τ post M w k
      (.root P (pc + 1) id w (D.write (v + ℓ) (readWords G.mem (G.aregs 0) n))) μ (φ ν + X G ν))
    (hi : P.at? pc = some (.call (.text wid emb G b hq fr) r))
    (entry : Prog.Enters wid emb fr r C Θ' v ℓ n 0 lv) (rel : S ν C μ) (small : C.fp ≤ own)
    (run : Goes (W := W.foreign) (byCalls E) τ' (fun G ν => τ + X G ν) guest 0 G (C.guest v ℓ lv) ν B)
    (soon : k ≤ W.horizon := by exact le_top) :
    Upto V τ post M w k (.root P pc id w C) μ (τ * Prog.entryCost Θ'.inW Θ'.outW v ℓ n 0 lv + (φ ν + B)) := by
  obtain rfl := entry.widths
  obtain _ | j := k
  · exact nofun
  exact (Upto.silent hV (by simp [hi]) (small.trans (le_add_self.trans (le_self_add.trans room)))
    (Prog.next_enter (X := ⟨P, pc, b, hq, v, ℓ, n, 0, lv⟩) hi entry rfl)
    (covered (Y := ⟨P, pc, b, hq, v, ℓ, n, 0, lv⟩) hV answers room back soon rfl j.le_succ
      (Control.balanced_root ..) rfl rel small)
    (allowed_of_ne hi)).mono (by omega) (by gcongr; exact run _ soon j j.lt_succ_self)

end QL.Tape
