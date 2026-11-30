/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.WriteSet
public import Crypto.Asm.Macro
public import Crypto.Comp.Answers
public import Crypto.Machine.Runs
import Crypto.Words.Memory

/-! # The runs of structured code

`Code.Runs Θ p M w c C s Q`: on `w` qubits and from the store `C`, the code `c` terminates, writes inside `M` only,
and has the effects of the computation `s`; where `s` returns `a`, `Q a` holds of the final store and of the time
taken, calls being charged the prices `p`. With a last argument `tot` that does not hold, the code follows `s` as far
as `s` returns. -/

namespace Crypto.Asm

open Prog (Store hostCost)
open ITree Crypto.Comp

variable {Ω Ξ Ω' Ξ' : Type}

/-- The interface of a hosted program: the widths its host names. -/
public abbrev guestSig (wid : Ω' → AOp × AOp) (emb : Ξ' → Ω') (C : Store) : QSig Ω' Ξ' :=
  (Callee.textArity emb (fun o => (wid o).1.eval C.aregs) fun o => (wid o).2.eval C.aregs).qsig

export Prog (after)

/-- The numbers that the call of a program at `b` reads in `C`: input at `v`, `ℓ` words in, `n` out, `k` qubits,
parameter `lv`. -/
public structure Frame.Reads (fr : Frame) (b : AOp) (C : Store) (v ℓ n k lv : ℕ) : Prop where
  base : b.eval C.aregs = v
  inWords : fr.inWords.eval C.aregs = ℓ
  outWords : fr.outWords.eval C.aregs = n
  qubits : fr.qubits.eval C.aregs = k
  param : fr.param.eval C.aregs = lv

/-- The numbers and the interface. -/
public structure Frame.Enters (fr : Frame) (wid : Ω' → AOp × AOp) (emb : Ξ' → Ω') (b : AOp) (C : Store)
    (Θ' : QSig Ω' Ξ') (v ℓ n k lv : ℕ) : Prop extends fr.Reads b C v ℓ n k lv where
  widths : guestSig wid emb C = Θ'

/-- The call of a guest but for the answers to its calls, which write inside `N`: the guest follows `t` as far as the
answers of `H` lead it, and `S` ties their state to the store and the time. -/
public structure Hosting [Fintype Ω'] {Θ : QSig Ω Ξ} (M N : WriteSet) (w : ℕ) (C : Store) (wid : Ω' → AOp × AOp)
    (emb : Ξ' → Ω') (A : Prog Ω' Ξ') (fr : Frame) (b : AOp) (v ℓ n k lv : ℕ) {Θ' : QSig Ω' Ξ'} {α σ : Type}
    (t : Comp Θ' α) (R : α → Store → Cost → Prop) (H : Handler Θ' Θ σ) (S : σ → Store → ℕ → Prop) (s₀ : σ)
    (Q : α × σ → Store → ℕ → Prop) : Prop where
  entry : fr.Enters wid emb b C Θ' v ℓ n k lv
  own : H.own = w
  result : M.Covers (v + ℓ) n
  guest : A.Partly Θ' k 0 (C.guest v ℓ lv) t R
  start : S s₀ C 0
  le : N ≤ M
  space : ∀ a G κ, R a G κ → (hostCost Θ' v ℓ n k lv κ 0).space + N.hosted ≤ M.hosted
  post : ∀ a G κ s D m es, (simulate H k t s₀).Path es (a, s) → R a G κ → S s D m →
    Q (a, s) (D.write (v + ℓ) (readWords G.mem (G.aregs 0) n)) ((hostCost Θ' v ℓ n k lv κ 0).steps + m)

namespace Code

mutual

/-- The runs of structured code; the primed rules take an intermediate postcondition `P`. -/
public inductive Runs (Θ : QSig Ω Ξ) (p : Prices Ω Ξ) : WriteSet → ℕ → Code Ω Ξ → Store → {α : Type} → Comp Θ α →
    (α → Store → ℕ → Prop) → (tot : Prop := True) → Prop where
  | skip {M w C α a tot} {Q : α → Store → ℕ → Prop} : Q a C 0 → Runs Θ p M w skip C (.done a) Q tot
  | atom {M w u C α a tot} {Q : α → Store → ℕ → Prop} :
      u.WritesInside M C → Q a (u.act C) (u.steps C) → Runs Θ p M w (atom u) C (.done a) Q tot
  | call {M w o b C v tot} {Q : BitVec (Θ.outW o) → Store → ℕ → Prop} : b.eval C.aregs = v →
      M.Covers (v + words (Θ.inW o)) (words (Θ.outW o)) →
      (∀ r, Q r (C.answered v (Θ.inW o) r) (Θ.callSteps (.inl o) + p (.inl o))) →
      Runs Θ p M w (call o b) C (perform (.call o) (readBits C.mem v _)) Q tot
  | qcall {M w o b C v tot} {Q : Unit → Store → ℕ → Prop} : b.eval C.aregs = v → 0 < Θ.block o → v + Θ.block o ≤ w →
      Q () C (Θ.callSteps (.inr o) + p (.inr o)) →
      Runs Θ p M w (qcall o b) C (perform (.qcall o) fun j => v + j) Q tot
  | gate {M w g bs C tot} {q : Fin g.numQubits → ℕ} {Q : Unit → Store → ℕ → Prop} : (∀ j, (bs j).eval C.aregs = q j) →
      (∀ j, q j < w) → Function.Injective q → Q () C 1 → Runs Θ p M w (gate g bs) C (perform (.gate g) q) Q tot
  | measure {M w d b C v tot} {Q : Bool → Store → ℕ → Prop} : b.eval C.aregs = v → v < w → d ∈ M.regs →
      (∀ m : Bool, Q m (C.setReg d (bitW m)) 1) → Runs Θ p M w (measure d b) C (perform .measure v) Q tot
  | host {M w C} {Ω' Ξ' : Type} [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] {wid} {emb : Ξ' → Ω'}
      {A h hq} {fr : Frame} {b v ℓ n k lv Θ'} {α σ : Type} {t : Comp Θ' α} {R : α → Store → Cost → Prop}
      {H : Handler Θ' Θ σ} {S : σ → Store → ℕ → Prop} {s₀ N} {Q : α × σ → Store → ℕ → Prop} {tot : Prop}
      (frame : Hosting M N w C wid emb A fr b v ℓ n k lv t R H S s₀ Q) (total : tot → (simulate H k t s₀).Total)
      (call : ∀ o q s D m, S s D m → Serves Θ p N H (v + ℓ + n) o q s D (after m S) (h o))
      (qcall : ∀ o s D m, S s D m → QServes Θ p N H o s D (after m S) (after m S) (hq o)) :
      Runs Θ p M w (host wid emb A h hq fr b) C (withQubits k (simulate H k t s₀)) Q tot
  | seq' {M w c₁ c₂ C tot} {α β : Type} {s : Comp Θ α} {k : α → Comp Θ β} {P Q} : Runs Θ p M w c₁ C s P tot →
      (∀ a D n, P a D n → Runs Θ p M w c₂ D (k a) (after n Q) tot) → Runs Θ p M w (seq c₁ c₂) C (s.bind k) Q tot
  | ite_pos {M w t c₁ c₂ C tot} {α : Type} {s : Comp Θ α} {Q} : t.Holds C →
      Runs Θ p M w c₁ C s (after t.size Q) tot → Runs Θ p M w (ite t c₁ c₂) C s Q tot
  | ite_neg {M w t c₁ c₂ C tot} {α : Type} {s : Comp Θ α} {Q} : ¬t.Holds C →
      Runs Θ p M w c₂ C s (after (t.size + 1) Q) tot → Runs Θ p M w (ite t c₁ c₂) C s Q tot
  | loop_exit {M w t c t' C α a tot} {Q : α → Store → ℕ → Prop} : t.Holds C → Q a C t.size →
      Runs Θ p M w (loop t c t') C (.done a) Q tot
  | loop_body' {M w t c t' C tot} {α β : Type} {s : Comp Θ α} {k : α → Comp Θ β} {P Q} : ¬t.Holds C →
      Runs Θ p M w c C s P tot →
      (∀ a D n, P a D n → t'.Holds D → Runs Θ p M w (loop t c t') D (k a) (after (t.size + n + t'.size) Q) tot) →
      (∀ a D n, P a D n → ¬t'.Holds D → ∃ b, k a = .done b ∧ Q b D (t.size + n + t'.size)) →
      Runs Θ p M w (loop t c t') C (s.bind k) Q tot
  /-- the code runs as any computation of the same shape, and more steps may be counted than were taken -/
  | rel {M w c C tot} {α β : Type} {s : Comp Θ α} {s' : Comp Θ β} {S : α → β → Prop} {P} {Q : β → Store → ℕ → Prop} :
      Runs Θ p M w c C s P tot → Rel S s s' → (∀ a b D n, S a b → P a D n → ∃ m, n ≤ m ∧ Q b D m) →
      Runs Θ p M w c C s' Q tot
  /-- registers that are restored need not be in the write set -/
  | restore {M N w c C tot} {α : Type} {s : Comp Θ α} {P Q : α → Store → ℕ → Prop} : Runs Θ p N w c C s P tot →
      (∀ a D n, P a D n → Q a D n ∧ Agree M.cells C D) → N.mem ⊆ M.mem → N.hosted ≤ M.hosted →
      Runs Θ p M w c C s Q tot
  | weaken {M w c C} {tot tot' : Prop} {α : Type} {s : Comp Θ α} {Q} : Runs Θ p M w c C s Q tot → (tot' → tot) →
      Runs Θ p M w c C s Q tot'
  | abort {M w c C} {α : Type} {Q : α → Store → ℕ → Prop} : Runs Θ p M w c C abort Q False

/-- From the store `D`, the binding of `o` answers `q` as `H` does in the state `s`, inside `N`; `post` holds of the
next state, the store and the time, the return included. Code finds the query at `buf`. -/
public inductive Serves (Θ : QSig Ω Ξ) (p : Prices Ω Ξ) : WriteSet → {Ω' Ξ' σ : Type} → {Θ' : QSig Ω' Ξ'} →
    Handler Θ' Θ σ → (buf : ℕ) → (o : Ω') → BitVec (Θ'.inW o) → σ → Store → (σ → Store → ℕ → Prop) →
    Code Ω Ξ (.binding false) → Prop where
  | code {N Ω' Ξ' σ} {Θ' : QSig Ω' Ξ'} {H : Handler Θ' Θ σ} {buf o q s D post c}
      (query : N.Covers buf (words (Θ'.inW o)))
      (run : Runs Θ p N H.own c (D.write buf (toWords q)) (H.call o q s)
        (fun x E m => x.1 = E.result _ ∧ post x.2 E (m + 1)) False) : Serves Θ p N H buf o q s D post (.code c)
  | same {N Ω' Ξ' σ} {Θ' : QSig Ω' Ξ'} {H : Handler Θ' Θ σ} {buf o q s D post o' s'} (handed : H.HandsOn o o' q s s')
      (next : post s' D (p (.inl o'))) : Serves Θ p N H buf o q s D post (.same o')
  | never {N Ω' Ξ' σ} {Θ' : QSig Ω' Ξ'} {H : Handler Θ' Θ σ} {buf o q s D post c} (unanswered : H.call o q s = abort) :
      Serves Θ p N H buf o q s D post (.code c)

/-- The same for a coherent name; `idle` holds after a call on an ill-formed block, for which code is not started. -/
public inductive QServes (Θ : QSig Ω Ξ) (p : Prices Ω Ξ) : WriteSet → {Ω' Ξ' σ : Type} → {Θ' : QSig Ω' Ξ'} →
    Handler Θ' Θ σ → Ξ' → σ → Store → (post idle : σ → Store → ℕ → Prop) → Code Ω Ξ (.binding true) → Prop where
  | qcode {N Ω' Ξ' σ} {Θ' : QSig Ω' Ξ'} {H : Handler Θ' Θ σ} {o s D post idle c s'}
      (run : Runs Θ p N (Θ'.block o + H.own) c D (H.qcall o s) (fun s' E m => post s' E (m + 1)) False)
      (silent : H.idle o s = .done s') (idled : idle s' D 0) : QServes Θ p N H o s D post idle (.code c)
  | qsame {N Ω' Ξ' σ} {Θ' : QSig Ω' Ξ'} {H : Handler Θ' Θ σ} {o s D post idle o' s' s''}
      (handed : H.QHandsOn o o' s s' s'') (next : post s' D (p (.inr o'))) (idled : idle s'' D (p (.inr o'))) :
      QServes Θ p N H o s D post idle (.qsame o')

end

namespace Runs

variable {Θ : QSig Ω Ξ} {p : Prices Ω Ξ} {M N : WriteSet} {w : ℕ} {c c₁ c₂ : Code Ω Ξ} {t t' : Test} {C : Store}
  {α β : Type} {s : Comp Θ α} {k : α → Comp Θ β} {P Q : α → Store → ℕ → Prop} {tot : Prop}

/-! ## Consequence -/

public theorem partly (h : Runs Θ p M w c C s Q tot) : Runs Θ p M w c C s Q False := h.weaken nofun

public theorem congr {s' : Comp Θ α} (h : Runs Θ p M w c C s Q tot) (e : s = s') : Runs Θ p M w c C s' Q tot := e ▸ h

/-- The result is renamed, and more steps may be counted than were taken. -/
public theorem map' {f : α → β} {Q : β → Store → ℕ → Prop} (h : Runs Θ p M w c C s P tot)
    (hi : ∀ a D n, P a D n → ∃ m, n ≤ m ∧ Q (f a) D m) : Runs Θ p M w c C (s.map f) Q tot :=
  h.rel (rel_map f s) fun a _ D n e => e ▸ hi a D n

/-- More steps may be counted than were taken. -/
public theorem slack (h : Runs Θ p M w c C s P tot) (hi : ∀ a D n, P a D n → ∃ m, n ≤ m ∧ Q a D m) :
    Runs Θ p M w c C s Q tot :=
  h.rel (rel_eq.2 rfl) fun a _ D n e => e ▸ hi a D n

public theorem mono (h : Runs Θ p M w c C s P tot) (hi : ∀ a D n, P a D n → Q a D n) : Runs Θ p M w c C s Q tot :=
  h.slack fun a D n hP => ⟨n, le_rfl, hi a D n hP⟩

public theorem map {f : α → β} {Q : β → Store → ℕ → Prop} (h : Runs Θ p M w c C s (fun a => Q (f a)) tot) :
    Runs Θ p M w c C (s.map f) Q tot :=
  h.map' fun _ _ n hQ => ⟨n, le_rfl, hQ⟩

/-- The result is a value that the computation renames. -/
public theorem of_map {f : α → β} {Q : β → Store → ℕ → Prop} (h : Runs Θ p M w c C (s.map f) Q tot) :
    Runs Θ p M w c C s (fun a => Q (f a)) tot :=
  h.rel (rel_map f s).flip fun _ _ _ n e hQ => ⟨n, le_rfl, e ▸ hQ⟩

/-- The result is that of a path. -/
public theorem and_path (h : Runs Θ p M w c C s Q tot) :
    Runs Θ p M w c C s (fun a D n => Q a D n ∧ ∃ es, s.Path es a) tot :=
  h.rel ((rel_eq.2 rfl).of_path fun es a b _ path e => (⟨e, es, path⟩ : a = b ∧ ∃ es, s.Path es b))
    fun _ _ _ n ⟨e, path⟩ hQ => ⟨n, le_rfl, e ▸ hQ, path⟩

/-- The run with the weight of its path. -/
public theorem weighed (h : Runs Θ p M w c C s Q tot) (v : Eff Ω Ξ → ℕ) (m : ℕ) : Runs Θ p M w c C (weigh v m s)
    (fun x D n => Q x.1 D n ∧ ∃ es, s.Path es x.1 ∧ x.2 = m + Trace.weight v es) tot :=
  h.rel (rel_weigh v m s) fun _ _ _ n ⟨e, path⟩ hQ => ⟨n, le_rfl, e ▸ hQ, e ▸ path⟩

/-- What holds of every result of the computation may be added to the postcondition. -/
public theorem and_all (h : Runs Θ p M w c C s Q tot) {Φ : α → Prop} (hs : s.All fun _ => Φ) :
    Runs Θ p M w c C s (fun a D n => Q a D n ∧ Φ a) tot :=
  h.and_path.mono fun _ _ _ ⟨hQ, _, path⟩ => ⟨hQ, hs.path path⟩

/-- A run without effects, its result being known. -/
public theorem at_result {a : α} (h : Runs Θ p M w c C (.done a) Q tot) :
    Runs Θ p M w c C (.done ()) (fun _ => Q a) tot :=
  h.rel (.done (R := fun b _ => b = a) rfl) fun _ _ _ n e hQ => ⟨n, le_rfl, e ▸ hQ⟩

public theorem to_result {a : α} (h : Runs Θ p M w c C (.done ()) (fun _ => Q a) tot) :
    Runs Θ p M w c C (.done a) Q tot :=
  .map (s := .done ()) (f := fun _ => a) h

public theorem of_skip (h : Runs Θ p M w .skip C s Q) : ∃ a n, s = .done a ∧ Q a C n := by
  generalize e : Code.skip = c, e' : True = tot at h
  induction h using Runs.rec (motive_2 := by intros; exact True) (motive_3 := by intros; exact True) with
  | skip h => exact ⟨_, _, rfl, h⟩
  | rel _ related h ih =>
    obtain ⟨a, _, rfl, hP⟩ := ih e e'
    cases related with | done related => exact (h a _ _ _ related hP).elim fun _ hQ => ⟨_, _, rfl, hQ.2⟩
  | restore _ h _ _ ih => obtain ⟨a, _, rfl, hP⟩ := ih e e'; exact ⟨_, _, rfl, (h a _ _ hP).1⟩
  | weaken _ h ih => exact ih e (eq_true (h (e' ▸ trivial))).symm
  | abort => exact (e' ▸ trivial : False).elim
  | _ => first | cases e | trivial

/-- A call with the query named. -/
public theorem call_with {o b v q} {Q : BitVec (Θ.outW o) → Store → ℕ → Prop} (hv : b.eval C.aregs = v)
    (read : readBits C.mem v _ = q) (hM : M.Covers (v + words (Θ.inW o)) (words (Θ.outW o)))
    (h : ∀ r, Q r (C.answered v (Θ.inW o) r) (Θ.callSteps (.inl o) + p (.inl o))) :
    Runs Θ p M w (.call o b) C (perform (.call o) q) Q tot :=
  read ▸ call hv hM h

/-! ## Sequencing and loops -/

public theorem seq {Q : β → Store → ℕ → Prop}
    (h : Runs Θ p M w c₁ C s (fun a D n => Runs Θ p M w c₂ D (k a) (after n Q) tot) tot) :
    Runs Θ p M w (.seq c₁ c₂) C (s.bind k) Q tot :=
  h.seq' fun _ _ _ => id

/-- A first part without effects. -/
public theorem seq_pure (h : Runs Θ p M w c₁ C (.done ()) (fun _ D n => Runs Θ p M w c₂ D s (after n Q) tot) tot) :
    Runs Θ p M w (.seq c₁ c₂) C s Q tot :=
  seq (k := fun _ => s) h

/-- A second part without effects. -/
public theorem seq_done (h : Runs Θ p M w c₁ C s (fun a D n => Runs Θ p M w c₂ D (.done a) (after n Q) tot) tot) :
    Runs Θ p M w (.seq c₁ c₂) C s Q tot :=
  (seq h).congr s.bind_done

public theorem atom_seq {u : Atom} (hu : u.WritesInside M C)
    (h : Runs Θ p M w c (u.act C) s (after (u.steps C) Q) tot) : Runs Θ p M w (.seq (.atom u) c) C s Q tot :=
  seq_pure (atom hu h)

public theorem ifNot_pos {a : α} (ht : t.Holds C) (h : Q a C t.size) : Runs Θ p M w (ifNot t c) C (.done a) Q tot :=
  loop_exit ht h

public theorem ifNot_neg (ht : ¬t.Holds C) (h : Runs Θ p M w c C s (after t.size Q) tot) :
    Runs Θ p M w (ifNot t c) C s Q tot :=
  (loop_body' ht h (fun _ _ _ _ => False.elim) fun a _ _ h _ => ⟨a, rfl, h⟩).congr s.bind_done

/-- One round of a `whileNot` loop. -/
public theorem whileNot_body {Q : β → Store → ℕ → Prop} (ht : ¬t.Holds C)
    (h : Runs Θ p M w c C s (fun a D n => Runs Θ p M w (whileNot t c) D (k a) (after (t.size + n + 1) Q) tot) tot) :
    Runs Θ p M w (whileNot t c) C (s.bind k) Q tot :=
  loop_body' ht h (fun _ _ _ h _ => h) fun _ _ _ _ h => (h trivial).elim

/-- A round without effects. -/
public theorem whileNot_pure (ht : ¬t.Holds C) (h : Runs Θ p M w c C (.done ())
    (fun _ D n => Runs Θ p M w (whileNot t c) D s (after (t.size + n + 1) Q) tot) tot) :
    Runs Θ p M w (whileNot t c) C s Q tot :=
  whileNot_body (k := fun _ => s) ht h

/-! ## Write sets -/

theorem frame_from (h : Runs Θ p M w c C s Q tot) (hM : M ≤ N) {B : Store} (hB : Agree N.cells B C) :
    Runs Θ p M w c C s (fun a D n => Q a D n ∧ Agree N.cells B D) tot := by
  induction h using Runs.rec
    (motive_2 := fun M _ _ _ _ H buf o q s D post b _ => M ≤ N → Agree N.cells B D →
      Serves Θ p M H buf o q s D (fun s' E m => post s' E m ∧ Agree N.cells B E) b)
    (motive_3 := fun M _ _ _ _ H o s D post idle b _ => M ≤ N → Agree N.cells B D →
      QServes Θ p M H o s D (fun s' E m => post s' E m ∧ Agree N.cells B E)
        (fun s' E m => idle s' E m ∧ Agree N.cells B E) b)
  case skip h => exact skip ⟨h, hB⟩
  case atom hu h => exact atom hu ⟨h, hB.trans (hu.mono hM).agree⟩
  case call hv hc h => exact call hv hc fun r => ⟨h r, hB.trans (Agree.write (length_toWords r ▸ hc.mono hM))⟩
  case qcall hv h0 hw h => exact qcall hv h0 hw ⟨h, hB⟩
  case gate hq hw hi h => exact gate hq hw hi ⟨h, hB⟩
  case measure hv hw hd h => exact measure hv hw hd fun m => ⟨h m, hB.trans (Agree.setReg (hM.cells hd) _)⟩
  case host S _ _ _ _ X total _ _ call qcall =>
    exact host (S := fun s D m => S s D m ∧ Agree N.cells B D)
      { X with
        start := ⟨X.start, hB⟩
        post a G κ s D m es path hR h := ⟨X.post a G κ s D m es path hR h.1,
          h.2.trans (Agree.write (by simpa [readWords] using X.result.mono hM))⟩ } total
      (fun o q s D m h => call o q s D m h.1 (X.le.trans hM) h.2) fun o s D m h => qcall o s D m h.1 (X.le.trans hM) h.2
  case seq' ih₁ ih₂ => exact seq' (ih₁ hM hB) fun a D n h => ih₂ a D n h.1 hM h.2
  case ite_pos ht _ ih => exact ite_pos ht (ih hM hB)
  case ite_neg ht _ ih => exact ite_neg ht (ih hM hB)
  case loop_exit ht h => exact loop_exit ht ⟨h, hB⟩
  case loop_body' ht _ _ h ih₁ ih₂ =>
    exact loop_body' ht (ih₁ hM hB) (fun a D n h h' => ih₂ a D n h.1 h' hM h.2) fun a D n h₁ h₂ =>
      (h a D n h₁.1 h₂).imp fun _ h => ⟨h.1, h.2, h₁.2⟩
  case rel related h ih =>
    exact rel (ih hM hB) related fun a b D n r h' => (h a b D n r h'.1).imp fun _ e => ⟨e.1, e.2, h'.2⟩
  case restore h hP hm hh _ =>
    exact restore h (fun a D n h => have := hP a D n h; ⟨⟨this.1, hB.trans (this.2.mono hM.cells)⟩, this.2⟩) hm hh
  case weaken h ih => exact weaken (ih hM hB) h
  case abort => exact abort
  case code query _ ih hM hB =>
    exact .code query ((ih hM (hB.trans (Agree.write (length_toWords _ ▸ query.mono hM)))).mono
      fun _ _ _ h => and_assoc.1 h)
  case same handed next _ hB => exact .same handed ⟨next, hB⟩
  case never unanswered _ _ => exact .never unanswered
  case qcode silent idled ih hM hB => exact .qcode (ih hM hB) silent ⟨idled, hB⟩
  case qsame handed next idled _ hB => exact .qsame handed ⟨next, hB⟩ ⟨idled, hB⟩

/-- Nothing changes outside the write set. -/
public theorem frame (h : Runs Θ p M w c C s Q tot) :
    Runs Θ p M w c C s (fun a D n => Q a D n ∧ Agree M.cells C D) tot :=
  h.frame_from le_rfl (.refl _ C)

/-- A run inside `M`, used inside a larger write set: nothing changes outside `M`. -/
public theorem use (h : Runs Θ p M w c C s P tot) (hM : M ≤ N)
    (hi : ∀ a D n, P a D n → Agree M.cells C D → Q a D n) : Runs Θ p N w c C s Q tot :=
  h.frame.restore (fun a D n h => ⟨hi a D n h.1 h.2, h.2.mono hM.cells⟩) hM.mem hM.hosted

/-- A run inside `M` is a run inside any larger write set. -/
public theorem enlarge (h : Runs Θ p M w c C s Q tot) (hM : M ≤ N) : Runs Θ p N w c C s Q tot :=
  h.use hM fun _ _ _ h _ => h

/-! ## Paths of the computation -/

/-- The postcondition can hold of the result of each path, and a run that halts has no other paths. -/
theorem paths (h : Runs Θ p M w c C s Q tot) : (tot → s.Total) ∧ ∀ es a, s.Path es a → ∃ D n, Q a D n := by
  have of_all {α} {s : Comp Θ α} {Φ : α → Prop} {tot : Prop} (h : s.All fun _ => Φ) :
      (tot → s.Total) ∧ ∀ es a, s.Path es a → Φ a :=
    ⟨fun _ => h.total, fun _ _ => h.path⟩
  have bind {α β} {s : Comp Θ α} {k : α → Comp Θ β} {Φ : α → Prop} {Ψ : β → Prop} {tot : Prop}
      (h : (tot → s.Total) ∧ ∀ es a, s.Path es a → Φ a)
      (hk : ∀ a, Φ a → (tot → (k a).Total) ∧ ∀ es b, (k a).Path es b → Ψ b) :
      (tot → (s.bind k).Total) ∧ ∀ es b, (s.bind k).Path es b → Ψ b :=
    ⟨fun e => all_bind.2 ((h.1 e).of_path fun _ a p => (hk a (h.2 _ a p)).1 e),
      fun _ _ p => have ⟨_, a, _, p₁, p₂, _⟩ := path_bind.1 p; (hk a (h.2 _ a p₁)).2 _ _ p₂⟩
  induction h using Runs.rec
    (motive_2 := fun _ _ _ _ _ H _ o q s _ post _ _ => ∀ es x, (H.call o q s).Path es x → ∃ E m, post x.2 E m)
    (motive_3 := fun _ _ _ _ _ H o s _ post idle _ _ => (∀ es x, (H.qcall o s).Path es x → ∃ E m, post x E m) ∧
      ∀ es x, (H.idle o s).Path es x → ∃ E m, idle x E m)
  case skip h | atom h | loop_exit h => exact of_all (.done ⟨_, _, h⟩)
  case call h => exact of_all (.ask ⟨0⟩ fun r => .done ⟨_, _, h r⟩)
  case qcall h | gate h => exact of_all (.ask ⟨()⟩ fun _ => .done ⟨_, _, h⟩)
  case measure h => exact of_all (.ask ⟨false⟩ fun r => .done ⟨_, _, h r⟩)
  case host S _ _ Q _ X total _ _ call qcall =>
    refine bind (of_all (total_alloc _)) fun _ _ => bind (Φ := fun x => ∃ D n, Q x D n) ⟨total, fun _ x sim => ?_⟩
      fun _ h => bind (of_all (total_free _)) fun _ _ => of_all (.done h)
    obtain ⟨_, path, -⟩ := path_simulate sim
    obtain ⟨_, _, -, _, -, hR⟩ := X.guest.path path
    obtain ⟨_, _, hS⟩ := invariant_simulate (J := fun s => ∃ D m, S s D m)
      (fun o q s _ _ ⟨D, m, hS⟩ p => (call o q s D m hS _ _ p).imp fun _ ⟨_, h⟩ => ⟨_, h⟩)
      (fun o s _ _ ⟨D, m, hS⟩ p => ((qcall o s D m hS).1 _ _ p).imp fun _ ⟨_, h⟩ => ⟨_, h⟩)
      (fun o s _ _ ⟨D, m, hS⟩ p => ((qcall o s D m hS).2 _ _ p).imp fun _ ⟨_, h⟩ => ⟨_, h⟩) ⟨_, _, X.start⟩ sim
    exact ⟨_, _, X.post _ _ _ _ _ _ _ sim hR hS⟩
  case seq' ih₁ ih₂ =>
    exact bind ih₁ fun a ⟨D, n, h⟩ => (ih₂ a D n h).imp_right fun ih _ _ p => (ih _ _ p).imp fun _ ⟨_, h⟩ => ⟨_, h⟩
  case ite_pos ih | ite_neg ih => exact ih.imp_right fun ih _ _ p => (ih _ _ p).imp fun _ ⟨_, h⟩ => ⟨_, h⟩
  case loop_body' t' _ _ _ _ _ _ _ _ _ _ _ stop ih₁ ih₂ =>
    refine bind ih₁ fun a ⟨D, n, h⟩ => ?_
    by_cases ht : t'.Holds D
    · exact (ih₂ a D n h ht).imp_right fun ih _ _ p => (ih _ _ p).imp fun _ ⟨_, h⟩ => ⟨_, h⟩
    · obtain ⟨b, e, h⟩ := stop a D n h ht
      exact e ▸ of_all (.done ⟨_, _, h⟩)
  case rel related h ih =>
    refine ⟨fun e => related.flip.total (ih.1 e), fun _ b p => ?_⟩
    obtain ⟨a, p', r⟩ := related.flip.path p
    obtain ⟨D, n, hP⟩ := ih.2 _ _ p'
    exact ⟨D, (h a b D n r hP).imp fun _ e => e.2⟩
  case restore h _ _ ih => exact ih.imp_right fun ih _ a p => (ih _ _ p).imp fun D => .imp fun n hP => (h a D n hP).1
  case weaken h ih => exact ⟨ih.1 ∘ h, ih.2⟩
  case abort => exact ⟨nofun, fun _ _ p => (not_path_abort p).elim⟩
  case code ih _ _ p => exact (ih.2 _ _ p).imp fun _ ⟨_, h⟩ => ⟨_, h.2⟩
  case same handed next _ _ p => exact ⟨_, _, handed.path p ▸ next⟩
  case never unanswered _ _ p => exact (not_path_abort (unanswered ▸ p)).elim
  case qcode silent idled ih =>
    exact ⟨fun _ _ p => (ih.2 _ _ p).imp fun _ ⟨_, h⟩ => ⟨_, h⟩, fun _ _ p => by cases silent ▸ p; exact ⟨_, _, idled⟩⟩
  case qsame handed next idled =>
    exact ⟨fun _ _ p => ⟨_, _, handed.path_qcall p ▸ next⟩, fun _ _ p => ⟨_, _, handed.path_idle p ▸ idled⟩⟩

public theorem total (h : Runs Θ p M w c C s Q tot) (halts : tot) : s.Total := h.paths.1 halts

/-- Every path ends, in a result for which the postcondition can hold. -/
public theorem all (h : Runs Θ p M w c C s Q) : s.All fun _ a => ∃ D n, Q a D n :=
  (h.total trivial).of_path h.paths.2

public theorem exists_post (h : Runs Θ p M w c C s Q) : ∃ a D n, Q a D n := h.all.exists.elim fun _ => id

/-! ## Renaming oracles -/

public theorem mapNames {Θ' : QSig Ω' Ξ'} (φ : Θ.Hom Θ') {p' : Prices Ω' Ξ'}
    (h : Runs Θ (p' ∘ Sum.map φ.call φ.qcall) M w c C s Q tot) :
    Runs Θ' p' M w (c.mapNames φ.call φ.qcall) C (Comp.mapNames φ s) Q tot := by
  induction h using Runs.rec
    (motive_2 := fun N _ _ _ _ H buf o q s D post b _ =>
      Serves Θ' p' N (H.mapNames φ) buf o q s D post (b.mapNames φ.call φ.qcall))
    (motive_3 := fun N _ _ _ _ H o s D post idle b _ =>
      QServes Θ' p' N (H.mapNames φ) o s D post idle (b.mapNames φ.call φ.qcall))
  case skip h => exact skip h
  case atom hu h => exact atom hu h
  case call o _ _ _ _ Q hv hc h =>
    refine (call (Q := fun r => Q (r.cast (φ.outW_eq o).symm)) hv (φ.inW_eq o ▸ φ.outW_eq o ▸ hc)
      fun r => ?_).map.congr ?_
    · simpa [Store.answered, QSig.callSteps, toWords_cast, φ.inW_eq, φ.outW_eq] using h (r.cast (φ.outW_eq o).symm)
    · simp [Comp.mapNames, cast_readBits]
  case qcall o _ _ _ _ _ hv h0 hw h =>
    exact qcall hv (φ.block_eq o ▸ h0) (φ.block_eq o ▸ hw) (by simpa [QSig.callSteps, φ.a_eq, φ.b_eq] using h)
  case gate hq hw hi h => exact gate hq hw hi h
  case measure hv hw hd h => exact measure hv hw hd h
  case host X total _ _ call qcall =>
    refine (host (H := Handler.mapNames _ φ)
      { X with post a G κ s D m es path :=
          (path_of_mapNames (mapNames_simulate φ .. ▸ path)).elim fun _ h => X.post a G κ s D m _ h.1 }
      (fun e => mapNames_simulate φ .. ▸ all_mapNames.2 (total e)) call qcall).congr ?_
    simp [withQubits, mapNames_simulate, Comp.alloc, free, apply_ite (Comp.mapNames φ), Comp.mapNames]
  case seq' ih₁ ih₂ => exact (seq' ih₁ ih₂).congr (mapNames_bind ..).symm
  case ite_pos ht _ ih => exact ite_pos ht ih
  case ite_neg ht _ ih => exact ite_neg ht ih
  case loop_exit ht h => exact loop_exit ht h
  case loop_body' ht _ _ h ih₁ ih₂ =>
    refine (loop_body' ht ih₁ ih₂ fun a D n h₁ h₂ => ?_).congr (mapNames_bind ..).symm
    obtain ⟨b, e, h⟩ := h a D n h₁ h₂
    exact ⟨b, e ▸ rfl, h⟩
  case rel related h ih => exact rel ih (related.mapNames φ) h
  case restore h hm hh ih => exact restore ih h hm hh
  case weaken h ih => exact weaken ih h
  case abort => exact abort
  case code query _ ih => exact .code query ih
  case same handed next => exact .same (handed.mapNames φ) next
  case never unanswered => exact .never (congrArg (Comp.mapNames φ) unanswered)
  case qcode silent idled ih => exact .qcode ih (congrArg (Comp.mapNames φ) silent) idled
  case qsame handed next idled => exact .qsame (handed.mapNames φ) next idled

end Runs

section
variable {Θ : QSig Ω Ξ} {p : Prices Ω Ξ} {N : WriteSet} {σ : Type} {Θ' : QSig Ω' Ξ'} {H : Handler Θ' Θ σ} {s : σ}
  {D : Store} {post idle post' idle' : σ → Store → ℕ → Prop}

/-- An answer changes nothing outside its write set. -/
public theorem Serves.frame {buf o q b} (h : Serves Θ p N H buf o q s D post b)
    (hp : ∀ s' E m, post s' E m → Agree N.cells D E → post' s' E m) : Serves Θ p N H buf o q s D post' b :=
  match h with
  | .code query run =>
    .code query (run.frame.mono fun _ _ _ h => ⟨h.1.1, hp _ _ _ h.1.2 (.trans (.write (length_toWords q ▸ query)) h.2)⟩)
  | .same handed next => .same handed (hp _ _ _ next (.refl ..))
  | .never unanswered => .never unanswered

@[inherit_doc Serves.frame]
public theorem QServes.frame {o b} (h : QServes Θ p N H o s D post idle b)
    (hp : ∀ s' E m, post s' E m → Agree N.cells D E → post' s' E m) (hi : ∀ s' m, idle s' D m → idle' s' D m) :
    QServes Θ p N H o s D post' idle' b :=
  match h with
  | .qcode run silent idled => .qcode (run.frame.mono fun _ _ _ h => hp _ _ _ h.1 h.2) silent (hi _ _ idled)
  | .qsame handed next idled => .qsame handed (hp _ _ _ next (.refl ..)) (hi _ _ idled)

end

end Code

end Crypto.Asm
