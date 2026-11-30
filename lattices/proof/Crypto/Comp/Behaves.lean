/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Qubits
public import Crypto.Comp.Loop

/-! # What the meaning of a program keeps to: it ends, counts its calls and stays on its qubits -/

namespace Crypto.Comp

open ITree

variable {Ω Ξ Ω' Ξ' α β σ : Type} {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Ξ'}

/-- Every path ends, the calls cost at most `calls p` at the prices `p`, the computation acts on `w` qubits and adds at
most `a`, and it is classical if `cl`. -/
public structure Behaves (t : Comp Θ α) (w : ℕ) (cl : Prop) (calls : Prices Ω Ξ → ℕ) (a : ℕ) : Prop where
  calls_le : ∀ p, t.CallsLe p (calls p)
  isScoped : t.Scoped w
  qubitsWithin : QubitsWithin ↑(w + a) w t
  classical : cl → t.Classical

namespace Behaves

variable {t : Comp Θ α} {w a n : ℕ} {cl : Prop} {c c' : Prices Ω Ξ → ℕ}

public theorem of_classical (h : t.Classical) (calls : ∀ p, t.CallsLe p (c p)) : t.Behaves w cl c a :=
  ⟨calls, h.scoped w, h.qubitsWithin (Nat.cast_le.2 (Nat.le_add_right ..)), fun _ => h⟩

public theorem done {x : α} : Behaves (.done x : Comp Θ α) w cl c a :=
  of_classical trivial fun _ => .done (Nat.zero_le _)

public theorem mono {cl' : Prop} {a' : ℕ} (h : t.Behaves w cl c a) (hc : ∀ p, c p ≤ c' p) (ha : a ≤ a')
    (hcl : cl' → cl := by exact id) : t.Behaves w cl' c' a' :=
  ⟨fun p => (h.calls_le p).mono (hc p), h.isScoped, h.qubitsWithin.mono (by gcongr), fun e => h.classical (hcl e)⟩

public theorem bind {f : α → Comp Θ β} (h : t.Behaves w cl c a) (hf : ∀ x, (f x).Behaves w cl c' a) :
    Behaves (t.bind f) w cl (fun p => c p + c' p) a :=
  ⟨fun p => (h.calls_le p).bind fun x => (hf x).calls_le p, h.isScoped.bind fun x => (hf x).isScoped,
    h.isScoped.qubitsWithin_bind h.qubitsWithin fun x => (hf x).qubitsWithin,
    fun e => (h.classical e).bind fun x => (hf x).classical e⟩

public theorem map (h : t.Behaves w cl c a) (f : α → β) : Behaves (t.map f) w cl c a :=
  ⟨fun p => all_map.2 (h.calls_le p), scopedFrom_map.2 h.isScoped, qubitsWithin_map.2 h.qubitsWithin,
    fun e => classical_map.2 (h.classical e)⟩

public theorem gate {g : Gate} {q : Fin g.numQubits → ℕ} {k : Unit → Comp Θ α} (lt : ∀ j, q j < w)
    (inj : q.Injective) (h : (k ()).Behaves w False c a) : Behaves (.ask (.gate g) q k) w False c a :=
  ⟨fun p => .ask ⟨()⟩ fun _ => by simpa [Eff.count] using h.calls_le p, ⟨lt, inj, h.isScoped⟩,
    ⟨h.qubitsWithin.le, fun _ => h.qubitsWithin⟩, nofun⟩

public theorem measure {q : ℕ} {k : Bool → Comp Θ α} (lt : q < w) (h : ∀ b, (k b).Behaves w False c a) :
    Behaves (.ask .measure q k) w False c a :=
  ⟨fun p => .ask ⟨false⟩ fun b => by simpa [Eff.count] using (h b).calls_le p, ⟨lt, fun b => (h b).isScoped⟩,
    ⟨(h false).qubitsWithin.le, fun b => (h b).qubitsWithin⟩, nofun⟩

/-- On other qubits. -/
public theorem rename (h : t.Behaves w cl c a) {top : ℕ} {ρ : ℕ → ℕ} (hρ : IsPlacement w top ρ) :
    (rename ρ t).Behaves top cl c a :=
  ⟨fun p => by simpa [CallsLe] using h.calls_le p, h.isScoped.rename hρ,
    qubitsWithin_rename.2 (h.isScoped.qubitsWithin_shift (e := 0) h.qubitsWithin _),
    fun e => ((h.classical e).rename_eq ρ).symm ▸ h.classical e⟩

public theorem withFresh {k : ℕ} (h : t.Behaves (k + w) cl c a) : (withFresh k w t).Behaves w False c (k + a) :=
  have placed := h.rename (isPlacement_exchange (w := k + w) (top := w + k) (n := w) (k := k))
  ⟨fun p => (placed.calls_le p).withQubits k, placed.isScoped.withQubits,
    .withQubits placed.isScoped (Nat.add_assoc .. ▸ placed.qubitsWithin), nofun⟩

public theorem mapNames (h : t.Behaves w cl c a) (φ : Θ.Hom Θ') :
    (mapNames φ t).Behaves w cl (fun p => c (φ.prices p)) a :=
  ⟨fun _ => (h.calls_le _).mapNames φ, h.isScoped.mapNames φ, h.qubitsWithin.mapNames φ,
    fun e => (h.classical e).mapNames φ⟩

public theorem forUntil {stop : Fin n → σ → Prop} {f : Fin n → σ → Comp Θ σ} (h : ∀ i s, (f i s).Behaves w cl c a)
    (s : σ) : Behaves (forUntil stop f s) w cl (fun p => n * c p) a := by
  classical
  induction n generalizing s with
  | zero => exact done
  | succ n ih =>
    rw [forUntil_succ]; split
    exacts [done, ((h 0 s).bind (ih fun i => h i.succ)).mono (fun _ => by rw [Nat.succ_mul, Nat.add_comm]) le_rfl]

public theorem forM {f : Fin n → σ → Comp Θ σ} (h : ∀ i s, (f i s).Behaves w cl c a) (s : σ) :
    Behaves (forM f s) w cl (fun p => n * c p) a := by
  simpa only [forUntil_const fun _ => False, not_false_eq_true, ite_true] using forUntil (stop := fun _ _ => False) h s

public theorem whileM {test : σ → Bool} {f : σ → Comp Θ σ} (h : ∀ s, (f s).Behaves w cl c a) (s : σ) :
    Behaves (whileM test f n s) w cl (fun p => n * c p) a :=
  whileM_eq_forUntil ▸ forUntil (fun _ => h) s

end Behaves

end Crypto.Comp
