/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Staged.Long.CTrial
import QL.Quantum.Stages.Rules.Along
public import QL.Quantum.Staged.Long.CStg
import QL.Quantum.Stages.Rules.Mat
import QL.Quantum.Stages.Rules.Forms

/-! # Classical steps inside a trial -/

public section

namespace QL

section
variable {K Y Z : Type}

theorem Trial.amp_knowing [Enc K] (v : K) (R : K → Trial Y) : (knowing v R).amp = (R v).amp := by
  classical
  funext t
  simp only [amp, knowing, Staged.mat_map_seq, Staged.mat_seq_holds_seq, Staged.mat_seq_adj_map, Staged.mat_heldBy,
    Staged.mat_ctl]
  exact Matrix.blockDiagonal'_apply_eq (fun k => (R k).circuit.mat) v t ()

theorem Trial.HasLaw.knowing [Enc K] {v : K} {R : K → Trial Y} {μ} (h : (R v).HasLaw μ) : (knowing v R).HasLaw μ :=
  fun y => amp_knowing v R ▸ h y

theorem Trial.occurs_knowing [Enc K] {v : K} {R : K → Trial Y} {y} : (knowing v R).Occurs y ↔ (R v).Occurs y := by
  rw [Occurs, amp_knowing]
  rfl

open Staged in
/-- Only the value `v` occurs in the register. -/
private theorem Trial.along_knowing [Enc K] (v : K) (R : K → Trial Y) :
    Along id id (given (⟨v, rfl⟩ : {k // k = v}) fun _ => (R v).circuit) (.map (⟨v, ·⟩) ⨾ holds (fun x => enc x.1) ⨾
      (.map id ⨾ heldBy (fun k => (R k).circuit) ⨾ .map id) ⨾ holds (fun x => enc x.1) ⨾
      (Staged.map (⟨v, ·⟩)).adj) := by
  have tag {A : K → Type} : (fun x : {k // k = v} × A v => (⟨v, x.2⟩ : Σ k, A k)).Injective := by
    rintro ⟨⟨_, rfl⟩, _⟩ ⟨⟨_, rfl⟩, _⟩ ⟨⟩; rfl
  have one : (fun _ : {k // k = v} => v).Injective := by rintro ⟨_, rfl⟩ ⟨_, rfl⟩ -; rfl
  have write {A : K → Type} : Along id (fun x : {k // k = v} × A v => (⟨v, x.2⟩ : Σ k, A k)) (.map (⟨v, rfl⟩, ·))
      (.map (⟨v, ·⟩)) := .map Function.injective_id tag (fun _ => rfl) fun a _ => ⟨a, rfl⟩
  have inner {A : K → Type} : (Sigma.map (fun _ : {k // k = v} => v) fun _ => id (α := A v)).Injective :=
    one.sigma_map fun _ => Function.injective_id
  have body := (Along.ctl (C := fun k => (R k).circuit) one fun _ => .refl _).guarded (v₀ := (enc ·.1))
    (v₀' := (enc ·.1)) (v := (enc ·.1)) (v' := (enc ·.1)) (by rintro ⟨⟨_, rfl⟩, _⟩; rfl) (by rintro ⟨⟨_, rfl⟩, _⟩; rfl)
  refine (write (A := fun _ => Unit)).seq (.seq (.holds (tag (A := fun _ => Unit)) ?_) (.seq (.seq
    (.map (tag (A := fun _ => Unit)) inner ?_ ?_) (body.seq (.map inner (tag (A := fun k => (R k).T)) ?_ ?_)))
    (.seq (.holds (tag (A := fun k => (R k).T)) ?_) (write (A := fun k => (R k).T)).adj)))
  · rintro ⟨⟨_, rfl⟩, _⟩; rfl
  · exact fun _ => rfl
  · rintro _ ⟨x, rfl⟩; exact ⟨(x.1, x.2), rfl⟩
  · exact fun _ => rfl
  · rintro _ ⟨x, rfl⟩; exact ⟨⟨x.1, x.2⟩, rfl⟩
  · rintro ⟨⟨_, rfl⟩, _⟩; rfl

theorem Trial.HasLaw.returning [Enc Z] (z : Z) : (returning z).HasLaw (.pure z) := (pure z).shown enc

theorem Trial.occurs_returning [Enc Z] {z z' : Z} : (returning z).Occurs z' ↔ z = z' := by
  simp [returning]

/-- The later circuit is classical. -/
theorem Trial.HasLaw.bind_pure {R : Trial Y} {μ} (h : R.HasLaw μ) {L : Y → Trial Z} {f : Y → Z}
    (hL : ∀ y, (L y).HasLaw (.pure (f y))) : (R.bind L).HasLaw (μ.map f) := h.bind fun y _ => hL y
end

variable [Extra] [Sockets] {Q : QCtx} {N W : Q.par.ι → ℕ} {K Y Z : Q.all.ι → Type} [∀ j, Enc (K j)] [∀ j, Enc (Y j)]
  [∀ j, Enc (Z j)] [∀ j, Enc.Injective (Y j)]

omit [∀ j, Enc (Y j)] [∀ j, Enc (Z j)] [∀ j, Enc.Injective (Y j)] in
/-- The value is computed on a local tape, is a part of the input of the circuit, and is uncomputed. -/
theorem LStgX.knowing {v : ∀ j, K j} {R : ∀ j, K j → Trial (Y j)} {β : ∀ j, Lay (R j (v j)).T} {O Z H S e}
    (hQ : Q.Fine) (hv : Poly Q.all v) (h : LStgX (Q.ext K fun j k => k = v j) False Z H N S e (fun _ => .unit) ⊤
      (fun p => β p.1) (fun p => O p.1) fun p => (R p.1 (v p.1)).circuit) :
    LStgX Q False Z H N S e (fun _ => .unit) ⊤ β O fun j => (Trial.knowing (v j) (R j)).circuit := by
  refine h.extended hQ hv fun i _ _ _ wf hD I => (Carries.given (K := fun j : Q.Over i => {k // k = v j})
    (v := fun _ => ⟨_, rfl⟩) (C := fun j _ => (R j (v j)).circuit) (I.pull fun j : Q.Over i => ⟨⟨j, v j, rfl⟩, j.2⟩) wf
      hD).imp fun φ _ _ _ c => ?_
  have padded := c.along (Op.ops.ignores _ False) (fun k => Trial.along_knowing (v (φ k)) (R _))
    ⟨fun _ _ => rfl, by simp⟩ ⟨fun _ _ => rfl, by simp⟩
  obtain ⟨_, _, _, rfl, written, rest⟩ := padded.of_seq fun _ => rfl
  obtain ⟨_, _, _, rfl, held, rest⟩ := rest.of_seq fun _ => rfl
  obtain ⟨_, _, _, rfl, body, erased⟩ := rest.of_seq fun _ => rfl
  exact written.seq (held.seq (body.id_seq.seq_id.seq erased))

omit [∀ j, Enc.Injective (Y j)] in
/-- The later circuit reads the value from the qubits that hold it. -/
theorem CTrial.knowing_share {v : ∀ j, K j} {R : ∀ j, K j → Trial (Y j)} (hQ : Q.Fine)
    (hv : Poly Q.all v) (h : ∀ {P}, Small Q.all K P → Poly (Q.ext K P).all (fun p => v p.1) →
      CTrial (Q.ext K P) N W fun p => R p.1 (v p.1)) : CTrial Q N W fun j => .knowing (v j) (R j) := by
  obtain ⟨small, out, γ, hγ, tidy, body⟩ := h hv.small (Poly.var.congr fun p => p.2.2)
  have once (p : (Q.ext K fun j k => k = v j).all.ι) : γ p = γ ⟨p.1, _, rfl⟩ := by obtain ⟨j, _, rfl⟩ := p; rfl
  rw [funext once] at body
  have computed := QCtx.Hom.cut (P := fun j k => k = v j) hv fun _ => rfl
  exact intro ((hv.small.bind small).mono fun j _ occurs => ⟨_, rfl, Trial.occurs_knowing.1 occurs⟩)
    (fun j t => by rw [Trial.amp_knowing])
    (fun j => hγ ⟨j, _, rfl⟩) (out.via computed) (tidy.via computed) ⟨body.1,
      body.2.imp fun _ h => ⟨h.1, LStgX.knowing hQ hv h.2⟩⟩

theorem CTrial.returning {z : ∀ j, Z j} (hQ : Q.Fine) (hW : Poly Q.par W) (hz : Poly Q.all z) :
    CTrial Q N W fun j => .returning (z j) := (pure hQ hW hz).shown

/-- The output is computed from that of `R`. -/
theorem CTrial.compute {R : ∀ j, Trial (Y j)} (h : CTrial Q N W R) {f : ∀ j, Y j → Z j}
    (hf : Poly (Q.all.ext Y fun j => (R j).Occurs) fun p => f p.1 p.2.1) : CTrial Q N W fun j => (R j).compute (f j) :=
  (h.map hf).shown

/-- Polynomially many executions of one circuit. -/
theorem CTrial.repeated {n : Q.par.ι → ℕ} {R : ∀ j, Trial (Y j)} (h : CTrial Q N W R) (hn : PolyU Q.par n) :
    CTrial Q N W fun j => .each (n (Q.π j)) fun _ => R j :=
  (each (R := fun j _ => R j) h.fine h.space hn h.weakenPar).absorb hn.bd fun _ => le_rfl

end QL
