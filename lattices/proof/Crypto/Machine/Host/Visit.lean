/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.Embedding
public import Crypto.Machine.Host.Serves
import Crypto.Machine.WellFormed
import Crypto.Machine.Paths
import CryptoMeta.IndexBound
import Crypto.Words.Memory

/-! # The host simulates its guest

The guest's control is embedded above the host's; its calls start code of the host or are calls of the host. -/

namespace Crypto.Prog

open ITree Crypto.Comp

variable {Ω Ξ Ω' Ξ' α β σ : Type} {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Ξ'} {P : Prog Ω Ξ} {w pc : ℕ} {C : Store}

/-! ## From the return of an activation -/

/-- A path of an activation, then the run from its return. -/
theorem Control.path_under {ρ τ : ℕ → ℕ} {st : List (StackFrame Ω Ξ)} {newer : List Store} {base base₀ : ℕ}
    (hρ : ∀ i, ρ (base + i) = base₀ + (i + (st.map (·.qubits)).sum)) {c : Control Ω Ξ Unit} {f es l}
    (p : (c.tree Θ base f).Path es l) (hl : c.WellFormed False base (base + c.qubits)) {t : Comp Θ β} {es' b}
    (p' : t.Path es' b) {Q : Store × Cost → β → Prop}
    (h : ∀ c' : Control Ω Ξ Unit, c'.Final → c'.stores = [l.1] → c'.a.store = 0 →
      ((Embedding.under ρ τ st newer).control c').Partly Θ base₀ t
        fun l' => Q (l'.1, ⟨l.2.steps, l.2.space + (Embedding.under ρ τ st newer).held⟩ + l'.2)) :
    ∃ f' l', (((Embedding.under ρ τ st newer).control c).tree Θ base₀ f').Path (Trace.rename ρ es ++ es') l' ∧
      Q l' b := by
  have fp := (Embedding.under ρ τ st newer).fp_control
  generalize (Embedding.under ρ τ st newer).held = m at h fp
  revert Q hl
  refine path_tree_induction (motive := fun _ c es l => c.WellFormed False base (base + c.qubits) →
    ∀ {Q : _ → β → Prop},
    (∀ c' : Control Ω Ξ Unit, c'.Final → c'.stores = [l.1] → c'.a.store = 0 →
      ((Embedding.under ρ τ st newer).control c').Partly Θ base₀ t
        fun l' => Q (l'.1, ⟨l.2.steps, l.2.space + m⟩ + l'.2)) →
    ∃ f' l', Path (tree Θ base₀ f' ((Embedding.under ρ τ st newer).control c)) (Trace.rename ρ es ++ es') l' ∧ Q l' b)
    (fun _ c hc hl Q h => ?_) (fun _ c es₁ r es₂ l hc p₁ _ ih hl Q h => ?_) p
  · obtain ⟨f', l', q, hQ⟩ := (h c hc (hl.final hc).1 (hl.final hc).2).2 _ _ p'
    have := (fp_le_space q).1
    refine ⟨f', l', q, ?_⟩
    convert hQ using 2
    ext <;> simp [← fp, this]
  · have cost (κ' : Cost) : (⟨r.2, c.fp + m⟩ : Cost) + (⟨l.2.steps, l.2.space + m⟩ + κ') =
        ⟨((⟨r.2, c.fp⟩ : Cost) + l.2).steps, ((⟨r.2, c.fp⟩ : Cost) + l.2).space + m⟩ + κ' := by
      ext <;> simp only [Cost.add_steps, Cost.add_space] <;> index_bound
    obtain ⟨f', l', q, hQ⟩ := ih (hl.of_path p₁) (Q := fun l' => Q (l'.1, ⟨r.2, c.fp + m⟩ + l'.2))
      fun c' hc' e e' => by simpa only [cost] using h c' hc' e e'
    refine ⟨f' + 1, _, tree_succ (Embedding.not_final _ hc) f' ▸ path_bind.2 ⟨_, (_, r.2), _,
      next_under hρ hl.balanced hc ▸ path_map.2 ⟨r, path_rename.2 ⟨_, p₁, rfl⟩, rfl⟩, path_map.2 ⟨l', q, rfl⟩, ?_⟩,
      fp c ▸ hQ⟩
    simp [Trace.rename]

/-- Code of the outermost program, called by `g`: its run, its return, then the run from there. -/
theorem Partly.serve {u : Comp Θ α} {R : α → Store → Cost → Prop} {b base : ℕ} (h : P.Partly Θ b 0 C u R)
    (win : ℕ → ℕ) {g : Act Ω Ξ} {dst bits : ℕ} {st : List (StackFrame Ω Ξ)} {newer : List Store} {k : α → Comp Θ β}
    {Q : Store × Cost → β → Prop} {top : ℕ} (htop : top = base + (st.map (·.qubits)).sum)
    (hk : ∀ a D κ, R a D κ → D.fp ≤ κ.space →
      ∀ π ≤ (⟨κ.steps + 1,
          κ.space + ((newer.map Store.fp).sum + (st.map fun f => f.qubits + f.record).sum + 1)⟩ : Cost),
        let c : Control Ω Ξ Unit := ⟨g, st, D :: newer, ()⟩
        (c.advance (c.C.write dst (toWords (D.result bits)))).Partly Θ base (k a) fun l => Q (l.1, π + l.2)) :
    Control.Partly Θ base ⟨.root P 0 win b, ⟨g, dst, bits, 0, 0, 1⟩ :: st, C :: newer, ()⟩
      ((place win b top u).bind k) Q := by
  refine ⟨nofun, fun _ _ p => ?_⟩
  obtain ⟨_, a, _, p₁, p₂, rfl⟩ := path_bind.1 p
  obtain ⟨_, p₀, rfl⟩ := path_rename.1 p₁
  obtain ⟨_, l, q, κ, hκ, r⟩ := h.path p₀
  rw [← control_under_root win top]
  refine Control.path_under (fun i => by rw [placement_add]; simp only [List.map_cons, List.sum_cons]; omega) q
    Control.wellFormed_start p₂ fun c' hc e e' => ?_
  obtain ⟨⟨P', pc', win', w', i, names, qnames⟩, st', l', _⟩ := c'
  obtain ⟨rfl, hc⟩ := hc
  cases e; cases e'
  have hD := (fp_le_of_path_tree q).2.trans hκ.2
  refine .silent (fun h => nomatch h.1) (Control.next_of_none (at?_eq_none_iff.2 hc)) ?_
  simp only [← add_assoc]
  convert hk a _ κ r hD _ ?_ using 1
  · simp [Control.pop, Control.advance, Embedding.control, Embedding.stores, Embedding.number, Control.C]
  have := hκ.1; have := hκ.2
  rw [Embedding.fp_control]
  simp only [Cost.le_def, Cost.add_steps, Cost.add_space, Embedding.held, Control.fp, List.map_cons, List.sum_cons,
    List.map_nil, List.sum_nil]
  index_bound

/-! ## The simulation of a guest -/

/-- The call of a text at `pc` of the outermost program `P`: the bindings and the numbers of the frame. -/
public structure Visit (Ω Ξ Ω' Ξ' : Type) : Type 1 where
  P : Prog Ω Ξ
  pc : ℕ
  h : Ω' → Binding Ω Ξ Ω
  hq : Ξ' → Binding Ω Ξ Ξ
  (v ℓ n k lv : ℕ)

namespace Visit

variable [Fintype Ω'] (X : Visit Ω Ξ Ω' Ξ') {ar : Arity Ω' Ξ'}

variable (ar w) in
/-- The embedding of the guest, the host having `w` qubits and the store `D`. -/
public abbrev embed (D : Store) : Embedding Ω Ξ Ω' Ξ' :=
  let a := (Act.root X.P X.pc id w).guest ar .nil X.h X.hq (X.v + X.ℓ + X.n) w X.k 1
  ⟨(· + w), (w + X.k + ·), a.names, a.qnames,
    [⟨.root X.P X.pc id w, X.v + X.ℓ, wordBits * X.n, 1, X.k, 1 + frameWords ar.inLen ar.outLen X.v X.ℓ X.n⟩], [D], []⟩

/-- The cost of the call, that of the guest being `g` and that of the host's code `h`. -/
abbrev cost (Θ' : QSig Ω' Ξ') (g h : Cost) : Cost := hostCost Θ' X.v X.ℓ X.n X.k X.lv g h

/-- The space that the frame takes besides the host's store. -/
public abbrev held (Θ' : QSig Ω' Ξ') : ℕ := X.k + (1 + frameWords Θ'.inW Θ'.outW X.v X.ℓ X.n)

/-- The cost before the guest's return. -/
def past (Θ' : QSig Ω' Ξ') (g h : Cost) : Cost where
  steps := entryCost Θ'.inW Θ'.outW X.v X.ℓ X.n X.k X.lv + g.steps + h.steps
  space := (X.cost Θ' g h).space

variable {X}

section
variable {g κh : Cost} {c d : ℕ} (hd : d ≤ κh.space)
include hd

theorem past_step (m : ℕ) : X.past Θ' g κh + ⟨m, c + (d + X.held Θ')⟩ ≤ X.past Θ' (g + ⟨m, c⟩) κh := by
  simp only [Cost.le_def, Cost.add_steps, Cost.add_space, past, hostCost]; index_bound

theorem past_serve {m m' : ℕ} {κ π : Cost} (hπ : π ≤ ⟨κ.steps + m', κ.space + (c + X.held Θ' + 1)⟩) :
    X.past Θ' g κh + ⟨m, c + (d + X.held Θ')⟩ + π ≤ X.past Θ' (g + ⟨m, c⟩) (κh + (κ + ⟨m', 0⟩)) := by
  simp only [Cost.le_def, Cost.add_steps, Cost.add_space, past, hostCost] at *; index_bound

theorem past_return {κg : Cost} (hg : g + ⟨0, c⟩ ≤ κg) :
    X.past Θ' g κh + ⟨1, c + (d + X.held Θ')⟩ ≤ X.cost Θ' κg κh := by
  simp only [Cost.le_def, Cost.add_steps, Cost.add_space, past, hostCost] at *; index_bound

end

public theorem fp_embed (D : Store) (c : Control Ω' Ξ' Unit) :
    ((X.embed w ar D).control c).fp = c.fp + (D.fp + X.held ar.qsig) := by
  simp [Embedding.fp_control, Embedding.held]

/-- What is embedded does not depend on the host's store. -/
public theorem control_embed (D D' : Store) {c : Control Ω' Ξ' Unit} (hc : c.Balanced) :
    (X.embed w ar D').control c = { (X.embed w ar D).control c with stores := D' :: c.stores } := by
  refine ((X.embed w ar D).control_older (l := [D']) rfl c).trans ?_
  obtain ⟨a, st, _ | ⟨G, l⟩, _⟩ := c
  exacts [(nomatch hc), rfl]

theorem push_embed (D : Store) {c : Control Ω' Ξ' Unit} (hc : c.Balanced) (a : Act Ω Ξ) (dst bits : ℕ) :
    let c' := (X.embed w ar D).control c
    c'.push a dst bits = ⟨a, ⟨c'.a, dst, bits, 0, 0, 1⟩ :: c'.stack, D :: c.stores, ()⟩ := by
  simp only [Control.push, List.append_nil, congrArg Control.stores (control_embed D D hc)]; rfl

/-- Code of the host answers the guest, whose call waits for `bits` bits at `dst`. -/
theorem serve {P' : Prog Ω Ξ} {u : Comp Θ α} {R : α → Store → Cost → Prop} {b dst bits : ℕ} {D D₀ : Store}
    (hP : P'.Partly Θ b 0 D u R) (win : ℕ → ℕ) {c : Control Ω' Ξ' Unit} (hc : c.Balanced)
    {t : α → Comp Θ β} {Q : Store × Cost → β → Prop}
    (ht : ∀ x D κ, R x D κ → D.fp ≤ κ.space → ∀ π ≤ (⟨κ.steps + 1, κ.space + (c.fp + X.held ar.qsig + 1)⟩ : Cost),
      ((X.embed w ar D).control (c.advance (c.C.write dst (toWords (D.result bits))))).Partly Θ w (t x)
        fun l => Q (l.1, π + l.2)) :
    let c' := (X.embed w ar D₀).control c
    Control.Partly Θ w ⟨.root P' 0 win b, ⟨c'.a, dst, bits, 0, 0, 1⟩ :: c'.stack, D :: c.stores, ()⟩
      ((place win b (X.k + c.qubits + w) u).bind t) Q := by
  refine hP.serve win ?_ fun x D κ r hD π hπ => ?_
  · have := (X.embed w ar D₀).qubits_control c
    simp only [Control.qubits, Embedding.qubits, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at this ⊢
    omega
  · have := ht x D κ r hD π (hπ.trans ⟨le_rfl, by
      simp [Embedding.control, Control.fp, Function.comp_def, held]; omega⟩)
    rwa [Embedding.control_advance _ hc, ← (X.embed w ar D).control_C, control_embed D₀ D hc] at this

variable {Rg : α → Store → Cost → Prop} {H : Handler ar.qsig Θ σ}
  {S : σ → Store → Cost → Prop} {t : α × σ → Comp Θ β} {R : β → Store → Cost → Prop}

variable (X H t R) in
/-- After the cost `π`, with the guest in state `c`, the host simulates `u` and goes on as `t`. -/
abbrev Runs (D : Store) (c : Control Ω' Ξ' Unit) (top : ℕ) (u : Comp ar.qsig α) (s : σ) (π : Cost) : Prop :=
  ((X.embed H.own ar D).control c).Partly Θ H.own
    ((simulate H top u s).bind fun x => (free X.k).bind fun _ => t x) fun l b => ∃ κ, π + l.2 ≤ κ ∧ R b l.1 κ

variable (X Rg H S t R) in
/-- After the guest's transition `τ` from a state of footprint `m`, the host simulates the rest. -/
abbrev Continues (τ : Transition ar.qsig) (m f : ℕ) (g : Cost) : Prop :=
  ∀ {es r u s D κh}, τ.Path es r →
    Rel (fun l a => ∃ κ, g + l.2 ≤ κ ∧ Rg a l.1 κ) ((r.1.tree _ X.k f).map fun l => (l.1, ⟨r.2, m⟩ + l.2)) u →
    S s D κh → D.fp ≤ κh.space → ∀ {top}, top = X.k + r.1.qubits →
    ∀ {π}, π ≤ X.past ar.qsig (g + ⟨r.2, m⟩) κh → X.Runs H t R D r.1 top u s π

variable {c : Control Ω' Ξ' Unit} {g κh : Cost} {s : σ} {D : Store} (hS : S s D κh) (hD : D.fp ≤ κh.space)
  (hn : c.Balanced)
include hS hD hn

omit hS hn in
/-- A transition of the guest that the host makes as it is. -/
theorem Continues.step {τ f} (rest : X.Continues Rg H S t R τ c.fp f g) {es r u s' top} (p : τ.Path es r)
    (hr : Rel (fun l a => ∃ κ, g + l.2 ≤ κ ∧ Rg a l.1 κ) ((r.1.tree _ X.k f).map fun l => (l.1, ⟨r.2, c.fp⟩ + l.2)) u)
    (hS : S s' D κh) (ht : top = X.k + r.1.qubits) :
    ((X.embed H.own ar D).control r.1).Partly Θ H.own ((simulate H top u s').bind fun x => (free X.k).bind fun _ => t x)
      fun l b => ∃ κ, X.past ar.qsig g κh + (⟨r.2, ((X.embed H.own ar D).control c).fp⟩ + l.2) ≤ κ ∧ R b l.1 κ := by
  simp only [← add_assoc (G := Cost), fp_embed]
  exact rest p hr hS hD ht (past_step hD _)

section Ask
variable {f : ℕ} {u : Comp ar.qsig α} (hc : ¬c.Final)
  (hr : Rel (fun l a => ∃ κ, g + l.2 ≤ κ ∧ Rg a l.1 κ)
    ((c.next ar.qsig X.k).bind fun r => (r.1.tree _ X.k f).map fun l => (l.1, ⟨r.2, c.fp⟩ + l.2)) u)
  (rest : X.Continues Rg H S t R (c.next ar.qsig X.k) c.fp f g)
include hc hr rest
omit hS

/-- The guest asks for `o`: the host's code runs, or the host's oracle answers. -/
theorem runs_call {o' r o} (hi : c.a.prog.at? c.a.pc = some (.call (.name o') r)) (e : c.a.names o' = .oracle o)
    (call : ∀ q, Serves H (X.v + X.ℓ + X.n) o q s D (after κh S) (X.h o)) :
    X.Runs H t R D c (X.k + c.qubits) u s (X.past ar.qsig g κh) := by
  have nf := (X.embed H.own ar D).not_final hc
  have next := Control.next_of_some (Θ := Θ) (base := H.own) (c := (X.embed H.own ar D).control c) hi
  have name : ((X.embed H.own ar D).control c).a.names o' =
      (Act.root X.P X.pc id H.own).link .oracle (X.v + X.ℓ + X.n) (ar.inLen o) (ar.outLen o) (X.h o) :=
    (congrArg _ e).trans (Embedding.entry_oracle ..)
  rw [Control.next_of_some hi] at hr rest
  simp only [nextInstr, e, nextCall] at hr rest
  simp only [nextInstr, name, Embedding.control_C] at next
  cases hr with | ask hr =>
  generalize c.C.aregs r = j at *
  replace call := call (readBits c.C.mem j _)
  generalize X.h o = b at call next
  obtain run | ⟨⟨hi, ho, e'⟩, hS'⟩ := call <;> simp only [Act.link, nextCall, Embedding.control_C] at next
  · rw [push_embed D hn] at next
    refine Control.Runs.silent nf next ?_
    simp only [simulate, ITree.bind_assoc]
    refine serve (X := X) (ar := ar) run id hn fun x _ _ hx hD' _ hπ => ?_
    simp only [← add_assoc (G := Cost), fp_embed, ← hx.1]
    exact rest (path_ask.2 ⟨x.1, [], rfl, .done _⟩) (hr x.1) hx.2 (hD'.trans (by simp)) rfl (past_serve hD hπ)
  · have answered {a b} (h : a = b) (l) (x : BitVec a) : c.C.answered j l (x.cast h) = c.C.answered j l x := by
      subst h; rfl
    simp only [Visit.Runs, simulate, e', cast_readBits, rename, renameQuery, ask_bind, done_bind]
    refine Control.Runs.step (s := perform _ _) nf (next ▸ .ask fun x => .done ?_)
    simp only [QSig.callSteps, ← hi, ho, ← answered ho, ← Embedding.control_advance _ hn]
    exact rest.step hD (path_ask.2 ⟨x.cast ho, [], rfl, .done _⟩) (hr _) (add_zero κh ▸ hS') rfl

/-- The same for a coherent name. -/
theorem runs_qcall {o' r o} (hi : c.a.prog.at? c.a.pc = some (.qcall o' r)) (e : c.a.qnames o' = .oracle o)
    (qcall : QServes H o s D (after κh S) (S · D κh) (X.hq o)) :
    X.Runs H t R D c (X.k + c.qubits) u s (X.past ar.qsig g κh) := by
  have nf := (X.embed H.own ar D).not_final hc
  have next := Control.next_of_some (Θ := Θ) (base := H.own) (c := (X.embed H.own ar D).control c) hi
  have name : ((X.embed H.own ar D).control c).a.qnames o' =
      (Act.root X.P X.pc id H.own).link .oracle (X.v + X.ℓ + X.n) (ar.qsig.a o) (ar.qsig.b o) (X.hq o) :=
    (congrArg _ e).trans (Embedding.entry_oracle ..)
  have width : ((X.embed H.own ar D).control c).a.w = c.a.w := rfl
  have win {i} (lt : i < c.a.w) : ((X.embed H.own ar D).control c).a.win i = c.a.win i + H.own :=
    ite_eq_left (.inl lt)
  rw [Control.next_of_some hi] at hr rest
  simp only [nextInstr, e, nextQCall] at hr rest
  simp only [nextInstr, name, Embedding.control_C] at next
  generalize c.C.aregs r = j at *
  generalize X.hq o = b at qcall next
  obtain ⟨run, idle, hS'⟩ | @⟨o₀, _, _, ⟨ha, hb, e₁, e₂⟩, hS₁, hS₂⟩ := qcall <;>
    simp only [Act.link, nextQCall, Embedding.control_C, width, ← Embedding.control_advance _ hn] at next
  · -- The name is bound by code, which is started if the block is well formed.
    by_cases fits : 0 < ar.qsig.block o ∧ j + ar.qsig.block o ≤ c.a.w <;>
      simp only [fits, and_self, ite_true, ite_false] at next hr rest <;> rcases hr with _ | hr
    · rw [push_embed D hn] at next
      refine Control.Runs.silent nf next ?_
      simp only [simulate, ITree.bind_assoc]
      rw [place, placement_blockWindow fun i lt => win ((Nat.add_lt_add_left lt j).trans_le fits.2)]
      refine serve run _ hn fun x D' κ' hx hD' π hπ => ?_
      simp only [← add_assoc (G := Cost), fp_embed, show ∀ x : BitVec 0, toWords x = [] from fun _ => rfl,
        Store.write, writeAt_nil]
      exact rest (.ask () (.done _)) (hr ()) hx (hD'.trans (by simp)) rfl (past_serve hD hπ)
    · refine Control.Runs.silent nf next ?_
      simp only [simulate, idle, rename_done, done_bind]
      exact rest.step hD (.ask () (.done _)) (hr ()) hS' rfl
  · -- The name is handed on: a call of the host's oracle, on the same block or idle.
    have block : Θ.block o₀ = ar.qsig.block o := by rw [QSig.block, ← ha, ← hb]
    have steps : Θ.callSteps (.inr o₀) = ar.qsig.callSteps (.inr o) := by simp only [QSig.callSteps, ← ha, ← hb]
    by_cases fits : 0 < ar.qsig.block o ∧ j + ar.qsig.block o ≤ c.a.w <;>
      simp only [fits, block ▸ fits, steps, and_self, ite_true, ite_false] at next hr rest <;> rcases hr with _ | hr <;>
      simp only [Visit.Runs, simulate, e₁, e₂, rename, renameQuery, ask_bind, done_bind]
    · have same (i : Fin (Θ.block o₀)) :
          placement (blockWindow (fun i : Fin (ar.qsig.block o) => c.a.win (j + i)) H.own)
            (ar.qsig.block o + H.own) (X.k + c.qubits + H.own) i =
          ((X.embed H.own ar D).control c).a.win (j + i) := by
        have := i.2
        rw [placement_of_lt (by omega), blockWindow, dite_eq_left (by omega), win (by omega)]
      simp only [same]
      refine Control.Runs.step (s := perform _ _) nf (next ▸ .ask fun _ => .done ?_)
      exact rest.step hD (.ask () (.done _)) (hr ()) (add_zero κh ▸ hS₁) rfl
    · refine Control.Runs.step (s := perform _ _) nf (next ▸ .ask fun _ => .done ?_)
      exact rest.step hD (.ask () (.done _)) (hr ()) hS₂ rfl

end Ask

variable (cont : ∀ a s G D κg κh, Rg a G κg → S s D κh →
    X.P.Partly Θ H.own (X.pc + 1) (D.write (X.v + X.ℓ) (readWords G.mem (G.aregs 0) X.n)) (t (a, s))
      (after (X.cost ar.qsig κg κh) R))
include cont

theorem runs_final (hc : c.Final) {a : α} (hr : ∃ κ, g + ⟨0, c.fp⟩ ≤ κ ∧ Rg a c.C κ) (top : ℕ) :
    X.Runs H t R D c top (.done a) s (X.past ar.qsig g κh) := by
  obtain ⟨κg, hκ, hr⟩ := hr
  have stack : ((X.embed H.own ar D).control c).stack = (X.embed H.own ar D).stack := by
    rw [Embedding.control, hc.1]; rfl
  refine Control.Runs.step (s := free X.k) (fun h => nomatch stack.symm.trans h.1) ?_
  rw [Control.next_of_none (c := Embedding.control ..) (at?_eq_none_iff.2 hc.2), fp_embed, nextRet, stack]
  refine rel_map_left.2 (.refl (fun _ => ?_) _)
  refine .mono (Eq.mp (congrArg (Control.Partly Θ _ · _ _) ?_) (cont _ _ _ _ _ _ hr hS))
    fun l _ ⟨κ, hl, r⟩ => ⟨_, add_assoc (G := Cost) .. ▸ Cost.add_le_add (past_return hD hκ) hl, r⟩
  have len : c.stores.length = 1 := by simpa [Control.Balanced, Control.guests, hc.1] using hn
  rw [Control.pop, Embedding.control_C, toWords_readBits_words, stack, control_embed D D hn]
  simp [Control.advance, Control.C, len]

open Control in
theorem runs (served : Served H S (X.v + X.ℓ + X.n) X.h X.hq) {f : ℕ}
    {u : Comp ar.qsig α} (hr : Rel (fun l a => ∃ κ, g + l.2 ≤ κ ∧ Rg a l.1 κ) (c.tree _ X.k f) u) :
    X.Runs H t R D c (X.k + c.qubits) u s (X.past ar.qsig g κh) := by
  induction f generalizing c u g κh s D with
  | zero | succ f ih =>
    by_cases hc : c.Final
    · rw [tree_final hc] at hr
      cases hr with | done hr => exact runs_final hS hD hn cont hc hr _
    first
    | rw [tree_zero hc] at hr; cases hr
      exact Control.Runs.abort
    | rw [tree_succ hc] at hr
      have nf := (X.embed H.own ar D).not_final hc
      have rest : X.Continues Rg H S t R (c.next ar.qsig X.k) c.fp f g :=
        fun {_ r _ _ _ _} p hr hS hD _ ht _ hπ =>
        ht ▸ (ih (g := g + Cost.mk r.2 c.fp) hS hD (hn.next.path p)
          (by simpa only [rel_map_left, add_assoc g] using hr)).mono
          fun _ _ ⟨κ, hκ, r⟩ => ⟨κ, (Cost.add_le_add hπ le_rfl).trans hκ, r⟩
      rcases (X.embed H.own ar D).moved_next (base := X.k) (base₀ := H.own) (Θ := ar.qsig)
        (Θ₀ := Θ) (fun i => by simp [Embedding.qubits]; omega) hn hc with hm | hm
      · cases hm with
        | call hi e => exact runs_call hD hn hc hr rest hi e fun q => served.call _ q _ _ _ hS
        | qcall hi e => exact runs_qcall hD hn hc hr rest hi e (served.qcall _ _ _ _ hS)
      · generalize e : c.next _ X.k = t₁, e' : Control.next Θ H.own _ = t₂ at hm hr rest
        cases hm with
        | silent hq => exact Control.Runs.silent nf e' (rest.step hD (.done _) hr hS (by rw [hq]))
        | gate hq | measure hq | alloc hq | free hq =>
          cases hr with | ask hr =>
          refine Control.Runs.step (s := perform _ _) nf (e' ▸ .ask fun x => .done ?_)
          exact rest.step hD (path_ask.2 ⟨x, [], rfl, .done _⟩) (hr x) hS (by first | omega | rw [hq])

end Visit

/-! ## From the call to the return -/

/-- The registers of `C` give a text that is called at `r` its buffer `v`, `ℓ` input and `n` result words, `k` qubits,
the parameter `lv` and the widths of `Θ'`. -/
public structure Enters (wid : Ω' → ℕ × ℕ) (emb : Ξ' → Ω') (fr : Callee.Frame) (r : ℕ) (C : Store) (Θ' : QSig Ω' Ξ')
    (v ℓ n k lv : ℕ) : Prop where
  base : C.aregs r = v
  inWords : C.aregs fr.ℓ = ℓ
  outWords : C.aregs fr.n = n
  qubits : fr.k.elim 0 C.aregs = k
  param : C.aregs fr.lv = lv
  widths : (Callee.textArity emb (fun o => C.aregs (wid o).1) fun o => C.aregs (wid o).2).qsig = Θ'

/-- The interface of a text whose widths are those of `ar`. -/
public theorem _root_.Crypto.Callee.textArity_qsig {ar : Arity Ω' Ξ'} {emb : Ξ' → Ω'} {inW outW : Ω' → ℕ}
    (hi : ∀ o, inW o = ar.inLen o) (ho : ∀ o, outW o = ar.outLen o)
    (he : emb = ar.emb := by first | rfl | exact funext nofun) : (Callee.textArity emb inW outW).qsig = ar.qsig := by
  rw [funext hi, funext ho, he]

/-- The call of a guest whose run on the fuel `f` has the shape of `g`. -/
public theorem Partly.callTree [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] {wid emb h hq fr}
    {A : Prog Ω' Ξ'} {r v ℓ n k lv f : ℕ} {g : Comp Θ' α} {Rg : α → Store → Cost → Prop} {H : Handler Θ' Θ σ}
    {S : σ → Store → Cost → Prop} {s₀ : σ} {t : α × σ → Comp Θ β} {R : β → Store → Cost → Prop}
    (hi : P.at? pc = some (.call (.text wid emb A h hq fr) r)) (entry : Enters wid emb fr r C Θ' v ℓ n k lv)
    (guest : Rel (fun l a => ∃ κ, l.2 ≤ κ ∧ Rg a l.1 κ) (A.tree Θ' k 0 (C.guest v ℓ lv) f) g) (own : H.own = w)
    (start : S s₀ C ⟨0, C.fp⟩) (served : Served H S (v + ℓ + n) h hq)
    (cont : ∀ a s G D κg κh, Rg a G κg → S s D κh →
      P.Partly Θ w (pc + 1) (D.write (v + ℓ) (readWords G.mem (G.aregs 0) n)) (t (a, s))
        (after (hostCost Θ' v ℓ n k lv κg κh) R)) :
    P.Partly Θ w pc C
      ((alloc k).bind fun _ => (simulate H k g s₀).bind fun x => (free k).bind fun _ => t x) R := by
  obtain ⟨rfl, rfl, rfl, hk, rfl, rfl⟩ := entry
  subst own
  refine Control.Runs.step (by simp [hi]) ?_
  rw [Control.next_of_some hi]
  simp only [nextInstr, Control.root_C, hk]
  refine rel_map_left.2 (.refl (fun _ => ?_) _)
  have := Visit.runs (X := ⟨P, pc, h, hq, _, _, _, k, _⟩) (g := 0) start le_rfl (Control.balanced_root ..) cont
    served (guest.mono fun _ _ => by rw [zero_add]; exact id)
  refine .mono (Eq.mp (congrArg (Control.Partly Θ _ · _ _) ?_) this) fun l _ ⟨κ, hκ, r⟩ => ⟨κ, le_trans ?_ hκ, r⟩
  · simp only [Control.push, Embedding.control, Embedding.act, Embedding.entry_oracle, Control.mk.injEq]
    refine ⟨congrArg (Act.mk _ _ · _ _ _ _) (funext fun j => ?_), rfl, rfl, trivial⟩
    simp only [Embedding.window, Control.qubits]; split <;> simp_all; omega
  simp only [Cost.le_def, Cost.add_steps, Cost.add_space, Visit.past, hostCost, Control.fp_root]
  index_bound

end Crypto.Prog
