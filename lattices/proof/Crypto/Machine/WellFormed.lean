/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.Tree
import Crypto.Machine.Moves

/-! # How frames lie among the stores and in the bank

The stores and qubits of the guests are stacked in the order of the calls. Each activation runs on a live store and
names distinct qubits between the first qubit of its own guest frame and the top; the code that it imports runs on an
older store and on qubits below. Transitions keep this, so the computation of a program is scoped. -/

namespace Crypto.Prog

open ITree Crypto.Comp

variable {Ω₀ Ξ₀ : Type}

/-- The activation names distinct qubits in `[lo, hi)`. -/
public structure Act.Between (a : Act Ω₀ Ξ₀) (lo hi : ℕ) : Prop where
  le : ∀ j < a.w, lo ≤ a.win j
  lt : ∀ j < a.w, a.win j < hi
  inj : ∀ i < a.w, ∀ j < a.w, a.win i = a.win j → i = j

/-- The window of coherent code: a block of the caller's window, then its own. -/
theorem Act.Between.lend {g a : Act Ω₀ Ξ₀} {lo mid hi v b : ℕ} (hg : g.Between mid hi)
    (ha : a.Between lo mid) (hlo : lo ≤ mid) (hhi : mid ≤ hi) (hb : v + b ≤ g.w) :
    (a.lend b fun i => g.win (v + i)).Between lo hi := by
  have lo (i) (hi : i < b) : mid ≤ g.win (v + i) := hg.le _ (by omega)
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun i hi j hj => ?_⟩ <;> dsimp only [Act.lend] at *
  · split
    exacts [hlo.trans (lo _ ‹_›), ha.le _ (by omega)]
  · split
    exacts [hg.lt _ (by omega), (ha.lt _ (by omega)).trans_le hhi]
  · split <;> split <;> intro e
    · have := hg.inj _ (by omega) _ (by omega) e; omega
    · have := lo i ‹_›; have := ha.lt (j - b) (by omega); omega
    · have := lo j ‹_›; have := ha.lt (i - b) (by omega); omega
    · have := ha.inj _ (by omega) _ (by omega) e; omega

mutual
/-- Store below `n`; under `p`, window below `hi`; imported code lies below the activation. -/
public inductive Act.Below (p : Prop) : Act Ω₀ Ξ₀ → (hi n : ℕ) → Prop where
  | mk {a : Act Ω₀ Ξ₀} {lo hi n : ℕ} (store : a.store < n) (le : lo ≤ hi) (within : p → a.Between lo hi)
      (names : ∀ o, Import.Below p (a.names o) lo a.store) (qnames : ∀ o, Import.Below p (a.qnames o) lo a.store) :
      Act.Below p a hi n
/-- The imported code, if any, lies below `hi` qubits and `n` stores. -/
public inductive Import.Below (p : Prop) : {N : Type} → Import Ω₀ Ξ₀ N → (hi n : ℕ) → Prop where
  | oracle {N : Type} {o : N} {hi n : ℕ} : Import.Below p (.oracle o) hi n
  | code {N : Type} {h : Act Ω₀ Ξ₀} {buf m m' hi n : ℕ} : Act.Below p h hi n →
      Import.Below p (.code (N := N) h buf m m') hi n
end

section
variable {p : Prop} {a g : Act Ω₀ Ξ₀} {hi hi' n n' : ℕ} {N N₀ : Type} {e : Import Ω₀ Ξ₀ N₀}

public theorem Act.Below.store_lt (h : a.Below p hi n) : a.store < n := by cases h; assumption

/-- The window lies in the bank, on distinct qubits. -/
public theorem Act.Below.window (h : a.Below p hi n) (hp : p) : a.Between 0 hi := by
  cases h with | mk _ _ within => exact ⟨fun _ _ => Nat.zero_le _, (within hp).lt, (within hp).inj⟩

public theorem Act.Below.mono (h : a.Below p hi n) (hhi : hi ≤ hi') (hn : n ≤ n') : a.Below p hi' n' := by
  cases h with | mk store le within names qnames =>
  exact .mk (store.trans_le hn) (le.trans hhi)
    (fun hp => ⟨(within hp).le, fun j hj => ((within hp).lt j hj).trans_le hhi, (within hp).inj⟩) names qnames

public theorem Import.Below.mono (h : e.Below p hi n) (hhi : hi ≤ hi') (hn : n ≤ n') : e.Below p hi' n' := by
  cases h with
  | oracle => exact .oracle
  | code h => exact .code (h.mono hhi hn)

/-- Neither the text nor the position matters. -/
public theorem Act.Below.text (h : a.Below p hi n) (P : Prog a.Ω a.Ξ) (t : ℕ) :
    Act.Below p { a with prog := P, pc := t } hi n := by
  cases h with | mk store le within names qnames =>
  exact .mk store le (fun hp => ⟨(within hp).le, (within hp).lt, (within hp).inj⟩) names qnames

public theorem Act.Below.names (h : a.Below p hi n) (o : a.Ω) : (a.names o).Below p hi a.store := by
  cases h with | mk _ le _ names => exact (names o).mono le le_rfl

public theorem Act.Below.qnames (h : a.Below p hi n) (o : a.Ξ) : (a.qnames o).Below p hi a.store := by
  cases h with | mk _ le _ _ qnames => exact (qnames o).mono le le_rfl

/-- Coherent code with a block of its caller's window. -/
theorem Act.Below.lend (h : g.Below p hi n) {o : g.Ξ} {buf m m' v b : ℕ} (e : g.qnames o = .code a buf m m')
    (hb : v + b ≤ g.w) : (a.lend b fun i => g.win (v + i)).Below p hi n := by
  cases h with | mk store le within _ qnames =>
  have ha := e ▸ qnames o
  cases ha with | code ha =>
  cases ha with | mk store' le' within' names' qnames' =>
  exact .mk (store'.trans store) (le'.trans le) (fun hp => (within hp).lend (within' hp) le' le hb) names' qnames'

theorem Act.Below.link (h : a.Below p hi n) {mine : N → Import Ω₀ Ξ₀ N₀} (hm : ∀ o, (mine o).Below p hi a.store)
    (buf m m' : ℕ) : (b : Binding a.Ω a.Ξ N) → (a.link mine buf m m' b).Below p hi n
  | .code P => .code (h.text P 0)
  | .same o => (hm o).mono le_rfl h.store_lt.le

/-- A guest: a new store, new qubits, its host's code and imports below. -/
public theorem Act.Below.guest (h : a.Below p hi n) {Ω' Ξ' : Type} (ar : Arity Ω' Ξ') (A : Prog Ω' Ξ') (b bq)
    (buf k : ℕ) : (a.guest ar A b bq buf hi k n).Below p (hi + k) (n + 1) :=
  .mk (lo := hi) (Nat.lt_succ_self n) (Nat.le_add_right ..)
    (fun _ => ⟨fun _ _ => Nat.le_add_right .., fun _ => (Nat.add_lt_add_left · _), fun _ _ _ _ => Nat.add_left_cancel⟩)
    (fun o => h.link h.names _ _ _ (b o)) fun o => h.link h.qnames _ _ _ (bq o)

end

/-- Pending calls are stacked from `base` qubits and one store to `top` qubits and `n` stores. -/
public inductive Stacked (p : Prop) (base : ℕ) : List (StackFrame Ω₀ Ξ₀) → (top n : ℕ) → Prop where
  | root : Stacked p base [] base 1
  | code {a st dst bits top n} : Stacked p base st top n → a.Below p top n →
      Stacked p base (⟨a, dst, bits, 0, 0, 1⟩ :: st) top n
  | guest {a st dst bits k m top n} : Stacked p base st top n → a.Below p top n →
      Stacked p base (⟨a, dst, bits, 1, k, m⟩ :: st) (top + k) (n + 1)

public theorem Stacked.sums {p : Prop} {base top n : ℕ} {st : List (StackFrame Ω₀ Ξ₀)} (h : Stacked p base st top n) :
    top = base + (st.map (·.qubits)).sum ∧ n = (st.map (·.stores)).sum + 1 := by
  induction h with
  | root => exact ⟨rfl, rfl⟩
  | code | guest => simp only [List.map_cons, List.sum_cons]; omega

/-- Store numbers are in range, frames are stacked up to `top`; under `p`, windows are in place. -/
public structure Control.WellFormed {χ : Type} (p : Prop) (base top : ℕ) (c : Control Ω₀ Ξ₀ χ) : Prop where
  stacked : Stacked p base c.stack top c.stores.length
  below : c.a.Below p top c.stores.length

section
variable {χ : Type} {p : Prop} {base top : ℕ} {c : Control Ω₀ Ξ₀ χ}

public theorem Control.WellFormed.top_eq (h : c.WellFormed p base top) : top = base + c.qubits := h.stacked.sums.1

public theorem Control.WellFormed.balanced (h : c.WellFormed p base top) : c.Balanced := h.stacked.sums.2

public theorem Control.WellFormed.store_lt (h : c.WellFormed p base top) : c.a.store < c.stores.length :=
  h.below.store_lt

public theorem Control.WellFormed.within (h : c.WellFormed p base top) (hp : p) : c.a.Between 0 top := h.below.window hp

public theorem Control.WellFormed.advance (h : c.WellFormed p base top) (C : Store) (t : ℕ) :
    (c.advance C t).WellFormed p base top :=
  ⟨by simpa using h.stacked, by simpa using h.below.text c.a.prog t⟩

public theorem Control.WellFormed.write (h : c.WellFormed p base top) (i buf : ℕ) (ws : List Word) :
    (c.write i buf ws).WellFormed p base top :=
  ⟨by simpa using h.stacked, by simpa using h.below⟩

theorem Control.WellFormed.pushCode (h : c.WellFormed p base top) {a : Act Ω₀ Ξ₀} (ha : a.Below p top c.stores.length)
    (dst bits : ℕ) : (c.push a dst bits).WellFormed p base top :=
  ⟨by simpa using h.stacked.code h.below, by simpa using ha⟩

theorem Control.WellFormed.pushGuest (h : c.WellFormed p base top) {a : Act Ω₀ Ξ₀} {k : ℕ}
    (ha : a.Below p (top + k) (c.stores.length + 1)) (dst bits m : ℕ) (G : Store) :
    (c.push a dst bits [G] k m).WellFormed p base (top + k) :=
  ⟨by simpa using h.stacked.guest h.below, by simpa using ha⟩

public theorem Control.WellFormed.pop (h : c.WellFormed p base top) {f st} (e : c.stack = f :: st) :
    f.qubits ≤ top ∧ (c.pop f).WellFormed p base (top - f.qubits) := by
  have hs := e ▸ h.stacked
  generalize hn : c.stores.length = n at hs
  cases hs with
  | code hs ha | guest hs ha =>
    refine ⟨by simp, by simpa [pop_stores, e, hn] using hs, ?_⟩
    simpa [pop_stores, hn] using ha.text _ _

end

variable {p : Prop} {base top : ℕ} {Θ : QSig Ω₀ Ξ₀} {c : Control Ω₀ Ξ₀ Unit}

public theorem Control.wellFormed_root {P : Prog Ω₀ Ξ₀} {pc w : ℕ} {win : ℕ → ℕ} {C : Store}
    (h : p → (∀ j < w, win j < base) ∧ ∀ i < w, ∀ j < w, win i = win j → i = j) :
    (Control.root P pc win w C).WellFormed p base base :=
  ⟨.root, .mk (lo := 0) Nat.one_pos (Nat.zero_le _) (fun hp => ⟨fun _ _ => Nat.zero_le _, (h hp).1, (h hp).2⟩)
    (fun _ => .oracle) fun _ => .oracle⟩

/-- Nothing is said of the window. -/
public theorem Control.wellFormed_start {P : Prog Ω₀ Ξ₀} {pc w : ℕ} {win : ℕ → ℕ} {C : Store} :
    (Control.root P pc win w C).WellFormed False base base :=
  wellFormed_root nofun

/-- The window is the whole bank. -/
public theorem Control.wellFormed_whole {P : Prog Ω₀ Ξ₀} {pc w : ℕ} {C : Store} :
    (Control.root P pc id w C).WellFormed p w w :=
  wellFormed_root fun _ => ⟨fun _ => id, fun _ _ _ _ => id⟩

theorem Control.WellFormed.top_eq_of_final (h : c.WellFormed p base top) (hc : c.Final) : top = base := by
  simpa [qubits, hc.1] using h.top_eq

/-- At the end only the first store is left. -/
public theorem Control.WellFormed.final (h : c.WellFormed p base top) (hc : c.Final) :
    c.stores = [c.C] ∧ c.a.store = 0 := by
  have len : c.stores.length = 1 := by simpa [Balanced, guests, hc.1] using h.balanced
  have zero : c.a.store = 0 := Nat.lt_one_iff.1 (len ▸ h.store_lt)
  obtain ⟨D, e⟩ := List.length_eq_one_iff.1 len
  simp [Control.C, e, zero]

/-- A transition has at most one effect, on qubits in use, and leads to well-formed states. -/
public inductive Transition.Shape (p : Prop) (base top : ℕ) : Transition Θ → Prop where
  | silent {r} : r.1.WellFormed p base top → Shape p base top (.done r)
  | call {o q} {k : BitVec (Θ.outW o) → Control Ω₀ Ξ₀ Unit × ℕ} : (∀ x, (k x).1.WellFormed p base top) →
      Shape p base top (.ask (.call o) q fun x => .done (k x))
  | qcall {o r} {q : Fin (Θ.block o) → ℕ} : 0 < Θ.block o → (p → (∀ j, q j < top) ∧ Function.Injective q) →
      r.1.WellFormed p base top → Shape p base top (.ask (.qcall o) q fun _ => .done r)
  | idle {o r} : r.1.WellFormed p base top → Shape p base top (.ask (.idle o) () fun _ => .done r)
  | gate {g r} {q : Fin g.numQubits → ℕ} : (p → (∀ j, q j < top) ∧ Function.Injective q) →
      r.1.WellFormed p base top → Shape p base top (.ask (.gate g) q fun _ => .done r)
  | measure {q : ℕ} {k : Bool → Control Ω₀ Ξ₀ Unit × ℕ} : (p → q < top) → (∀ x, (k x).1.WellFormed p base top) →
      Shape p base top (.ask .measure q fun x => .done (k x))
  | alloc {n : ℕ} {r} : r.1.WellFormed p base (top + n) → Shape p base top (.ask .alloc n fun _ => .done r)
  | free {n : ℕ} {r} : 0 < n → n ≤ top → r.1.WellFormed p base (top - n) →
      Shape p base top (.ask .free n fun _ => .done r)

public theorem Control.WellFormed.next (h : c.WellFormed p base top) : (c.next Θ base).Shape p base top := by
  have stay := h.advance
  have ha := h.within
  refine next_cases fun t move => ?_
  cases move
  case rest => exact .silent h
  case back e =>
    obtain ⟨le, h'⟩ := h.pop e
    unfold Comp.free
    split
    · next h0 => exact .silent (by simpa only [h0, Nat.sub_zero] using h')
    · exact .free (by omega) le h'
  case gate lt inj =>
    exact .gate (fun hp => ⟨fun j => (ha hp).lt _ (lt j), fun i j e => inj ((ha hp).inj _ (lt i) _ (lt j) e)⟩) (stay ..)
  case measure lt => exact .measure (fun hp => (ha hp).lt _ lt) fun _ => stay ..
  case ask => exact .call fun _ => stay ..
  case serve o _ _ _ _ _ _ e =>
    cases e ▸ h.below.names o with | code below =>
    exact .silent ((h.pushCode (below.mono le_rfl h.store_lt.le) ..).write ..)
  case enter k _ _ _ _ _ _ _ _ _ =>
    rw [← h.top_eq]
    unfold Comp.alloc
    split
    · next h0 => subst h0; exact .silent (h.pushGuest (k := 0) (h.below.guest ..) ..)
    · exact .alloc (h.pushGuest (h.below.guest ..) ..)
  case qask pos fits =>
    exact .qcall pos (fun hp => ⟨fun j => (ha hp).lt _ (by omega), fun i j e =>
      Fin.ext (Nat.add_left_cancel ((ha hp).inj _ (by omega) _ (by omega) e))⟩) (stay ..)
  case idle => exact .idle (stay ..)
  case qserve e fits => exact .silent (h.pushCode (h.below.lend e fits) ..)
  all_goals exact .silent (stay ..)

/-- The states that a transition leads to are well formed. -/
public theorem Control.WellFormed.of_path (h : c.WellFormed p base top) {es r} (hp : (c.next Θ base).Path es r) :
    r.1.WellFormed p base (base + r.1.qubits) := by
  have hn := h.next (Θ := Θ)
  generalize c.next Θ base = t at hn hp
  cases hn <;> cases hp <;> (try cases ‹Path (.done _) _ _›)
  case call h _ | measure h _ => exact (h _).top_eq ▸ h _
  all_goals next h => exact h.top_eq ▸ h

theorem Control.WellFormed.scopedFrom_tree (h : c.WellFormed True base top) (fuel : ℕ) :
    ScopedFrom base top (c.tree Θ base fuel) := by
  induction fuel generalizing c top with
  | zero =>
    unfold tree; split
    · exact h.top_eq_of_final ‹_›
    · trivial
  | succ fuel ih =>
    unfold tree; split
    · exact h.top_eq_of_final ‹_›
    · have hn := h.next (Θ := Θ)
      generalize c.next Θ base = t at hn
      cases hn <;> simp only [done_bind, ask_bind, ScopedFrom, scopedFrom_map]
      case silent h | idle h | alloc h => exact ih h
      case call h => exact fun x => ih (h x)
      case qcall hq h | gate hq h => exact ⟨(hq trivial).1, (hq trivial).2, ih h⟩
      case measure hq h => exact ⟨hq trivial, fun x => ih (h x)⟩
      case free hn h => exact ⟨by have := h.top_eq; omega, ih h⟩

variable {P : Prog Ω₀ Ξ₀} {w pc : ℕ} {C : Store}

public theorem scoped_tree (fuel : ℕ) : Scoped w (P.tree Θ w pc C fuel) :=
  Control.wellFormed_whole.scopedFrom_tree fuel

end Crypto.Prog
