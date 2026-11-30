/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Stacks.Adapter
public import QL.Host.Stacks.Serving

/-! # A guest with long input and long result behind a port

The adapter stands between the host and the guest, so the host passes single words only. -/

public section

open scoped ENNReal

namespace QL.Tape

open QL.BinaryTree Alg Crypto

/-! ## What the adapter is worth -/

section
variable {Ω' ω' : Type} {Θ' : QSig Ω' Empty} {E : FnT (callSig Θ') ω'} {τ x y : ℝ≥0∞} {ν : ω'}

variable (Θ') in
/-- The names of the guest, and the port. -/
@[expose, reducible] def ported : QSig (Adjoin Ω') Empty := ⟨(·.elim 64 Θ'.inW), (·.elim 64 Θ'.outW), nofun, nofun⟩

/-- A bit is handed in, or a symbol is taken. -/
private noncomputable def portCall (q : BitVec 64) (Y : BitVec 64 → List Sym → ℝ≥0∞) (p : List Sym) : ℝ≥0∞ :=
  if q.getLsbD 0 then ⨆ a, Y a (some (q.getLsbD 1) :: p) else
    p.casesOn ⊤ fun s p => ⨆ (a) (_ : portSym (bitList a) = s), Y a p

variable (E) in
/-- The state also holds the symbols of the port; only the mark is left while the guest runs. -/
private noncomputable def portFn : FnT (callSig (ported Θ')) (List Sym × ω')
  | ⟨none, q⟩, Y, (p, ν) => portCall q (fun a p => Y a (p, ν)) p
  | ⟨some o, q⟩, Y, (p, ν) => ⨅ _ : p = [none], E ⟨o, q⟩ (fun a ν => Y a (p, ν)) ν

private theorem good_portFn (hE : E.Good ⊤) : (portFn E).Good ⊤ := .of_apply <| by
  rintro ⟨_ | o, q⟩ f g c le ⟨p, ν⟩ <;> simp only [portFn, portCall]
  · split
    · exact iSup_le fun a => (le a trivial _).trans (add_le_add_right (le_iSup (g · _) a) c)
    · cases p
      exacts [le_add_self, iSup₂_le fun a same =>
        (le a trivial _).trans (add_le_add_right (by exact le_iSup₂_of_le a same le_rfl) c)]
  · rw [ENNReal.add_iInf]
    exact iInf_mono fun _ => hE.le_apply ⟨o, q⟩ _ _ c (fun a _ _ => le a trivial _) ν

/-- The port does what `portFn` says. -/
private theorem portFn_reply (q : BitVec 64) (σ : St) (p ν Y) : portFn E ⟨none, q⟩ Y (p, ν) = ⊤ ∨
    ((bitList q).headD false = false → σ.set 0 p 0 ≠ []) ∧ (portReply (σ.set 0 p) (bitList q)).1.length = 64 ∧
      ∃ p', (portReply (σ.set 0 p) (bitList q)).2 = σ.set 0 p' ∧
        Y (Common.word 64 (portReply (σ.set 0 p) (bitList q)).1) (p', ν) ≤ portFn E ⟨none, q⟩ Y (p, ν) := by
  obtain ⟨r, bits, len⟩ : ∃ r, bitList q = q.getLsbD 0 :: q.getLsbD 1 :: r ∧ r.length = 62 :=
    ⟨(bitList q).tail.tail, rfl, by simp only [List.length_tail, length_bitList]⟩
  simp only [bits, portFn, portCall, portReply, List.headD_cons, List.tail_cons]
  generalize q.getLsbD 0 = f, q.getLsbD 1 = b
  cases f <;> simp only [Bool.false_eq_true, ite_true, ite_false, Bool.cond_true, Bool.cond_false]
  · obtain _ | ⟨s, p⟩ := p
    · exact .inl rfl
    refine .inr ⟨by simp, by simp [len], p, by ext k : 1; by_cases k = 0 <;> simp [*], le_iSup₂_of_le _ ?_ le_rfl⟩
    rw [bitList_word_of_length (by simp [len])]
    cases s <;> simp [St.top, portSym]
  · exact .inr ⟨nofun, by simp [len], some b :: p, by ext k : 1; by_cases k = 0 <;> simp [*], le_iSup (Y · _) _⟩

variable (E τ) in
/-- The calls of the adapter: of the port, and of the guest. -/
private noncomputable def adapterFn (G : Prog Ω' Empty) :
    Raw → (List Word → List Sym × ω' → ℝ≥0∞) → List Sym × ω' → ℝ≥0∞
  | (false, n, q), Y, μ => ⨅ _ : n = 1 ∧ q.length = 64, portFn E ⟨none, Common.word 64 q⟩ (fun a => Y (toWords a)) μ
  | (true, n, q), Y, μ => ran E τ ⊤ (fun ν μ => μ = ([none], ν)) G (pack q) n Y μ

variable {G : Prog Ω' Empty}

private theorem adapterFn_le (hE : E.Good ⊤) (q Y Y' c) (le : ∀ ws μ, Y ws μ ≤ c + Y' ws μ) (μ) :
    adapterFn E τ G q Y μ ≤ c + adapterFn E τ G q Y' μ := by
  obtain ⟨_ | _, n, q⟩ := q
  · simp only [adapterFn, ENNReal.add_iInf]
    exact iInf_mono fun _ => (good_portFn hE).le_apply ⟨none, _⟩ _ _ c (fun _ _ _ => le ..) μ
  · simp only [adapterFn]
    exact ran_le hE le μ

private noncomputable abbrev rawA (E : FnT (callSig Θ') ω') (τ x y : ℝ≥0∞) (G : Prog Ω' Empty) :=
  (calledIf (G := Unit) (callsOnly (adapterFn E τ G)) x ⊤ ⊤).price y

private theorem wp_port (le : x ≤ y) (c : Option Bool) (f) (s : Sym) (p : List Sym) :
    (port c).wp (rawA E τ x y G) y f (c.elim (s :: p) fun _ => p, ν) ≤
      130 * y + (y + ⨆ (s') (_ : c = none → s' = s), f s' (c.elim p fun b => some b :: p, ν)) := by
  rw [wp_shortCall, show (130 : ℝ≥0∞) * y = y + y * (1 + 64 * 1 + (portWord c).length : ℕ) by simp [portWord]; ring,
    add_assoc]
  refine add_le_add_right ((iInf_le _ trivial).trans (add_le_add (mul_le_mul_left le _)
    ((iInf_le _ ⟨rfl, by simp [portWord]⟩).trans ?_))) _
  have read (a : BitVec 64) (μ) : ⨅ (_ : (toWords a).length = 1) (_ : True), y + f (portSym (unpack (toWords a))) μ ≤
      y + f (portSym (bitList a)) μ := (unpack_toWords (m := 1) a :) ▸ iInf₂_le (length_toWords a) trivial
  have flag : (Common.word 64 (portWord c)).getLsbD 0 = c.isSome := getLsbD_word ..
  have bit : (Common.word 64 (portWord c)).getLsbD 1 = c.getD false := getLsbD_word ..
  cases c <;> simp only [portFn, portCall, Option.elim, flag, bit, Option.isSome, Option.getD, Bool.false_eq_true,
      ite_true,
    ite_false]
  · exact iSup₂_le fun a same => (read a _).trans (add_le_add_right (by exact le_iSup₂_of_le _ (fun _ => same) le_rfl)
        y)
  · exact iSup_le fun a => (read a _).trans (add_le_add_right (by exact le_iSup₂_of_le _ nofun le_rfl) y)

private theorem wp_fetch (le : x ≤ y) (f) (l : List Bool) (p : List Sym) :
    (loop (fetchOne port) ⟨[]⟩).wp (rawA E τ x y G) y f (l.map some ++ none :: p, ν) ≤
      (133 * (l.length + 1) : ℕ) * y + f ⟨l⟩ (p, ν) := by
  refine (wp_loop_le_apply (fun got μ => ⨅ (r : List Bool) (_ : μ = (r.map some ++ none :: p, ν)),
    (133 * (r.length + 1) : ℕ) * y + f ⟨got.val ++ r⟩ (p, ν)) (fun got μ => le_iInf₂ ?_) _ _).trans
    (iInf₂_le_of_le l rfl le_rfl)
  rintro (_ | ⟨b, r⟩) rfl <;> rw [fetchOne, wp_bind] <;>
    refine (add_le_add_right (wp_port le none _ _ _) _).trans ?_ <;>
    simp only [forall_const, iSup_iSup_eq_left, wp_charge_apply, Option.elim, Sum.elim_inl, Sum.elim_inr]
  · exact le_of_eq (by simp; ring)
  · grw [iInf_le _ r, iInf_le _ rfl]
    exact le_of_eq (by simp; ring)

private theorem wp_send (le : x ≤ y) (f) (l : List Bool) (p : List Sym) :
    (loop (sendOne port) ⟨l⟩).wp (rawA E τ x y G) y f (p, ν) ≤
      (134 * (l.length + 1) : ℕ) * y + f () (laid l ++ p, ν) := by
  refine (wp_loop_le_apply (fun r μ => ⨅ (p') (_ : μ = (p', ν) ∧ laid r.val ++ p' = laid l ++ p),
    (134 * (r.val.length + 1) : ℕ) * y + f () (laid l ++ p, ν)) (fun r μ => le_iInf₂ ?_) _ _).trans
    (iInf₂_le_of_le p ⟨rfl, rfl⟩ le_rfl)
  obtain ⟨_ | ⟨b, r⟩⟩ := r <;> rintro p' ⟨rfl, sent⟩ <;> rw [sendOne, wp_after_apply, ← sent]
  · rw [← add_assoc]
    exact add_le_add_left (by simp [← two_mul]; gcongr; norm_num) _
  · simp only [List.head?_cons, Option.elim, wp_bind, List.tail_cons]
    refine (add_le_add_right (add_le_add_right (wp_port le (some b) _ none _) _) _).trans ?_
    simp only [wp_charge_apply, Option.elim, Sum.elim_inl, reduceCtorEq, false_implies, ciSup_const]
    grw [iInf_le _ (some b :: p'), iInf_le _ ⟨rfl, by simp [laid]⟩, sent]
    exact le_of_eq (by simp; ring)

private theorem wp_call (le : x ≤ y) {β q n μ} (k : List Bool → Alg (rawSig Unit) β) (f) :
    ((ask (rawQ () (true, n, q))).bind k).wp (rawA E τ x y G) y f μ ≤ y + (y * (1 + 64 * n + q.length : ℕ) +
      ran E τ ⊤ (fun ν μ => μ = ([none], ν)) G (pack q) n
        (fun ws μ => ⨅ (_ : ws.length = n) (_ : True), (k (unpack ws)).wp (rawA E τ x y G) y f μ) μ) :=
  add_le_add_right ((iInf_le _ trivial).trans (add_le_add_left (mul_le_mul_left le _) _)) y

/-- The symbols that tell the adapter the input `q` and the number `n` of words of the result. -/
@[expose] def commission (q : List Bool) (n : ℕ) : List Sym := q.map some ++ none ::
    (.replicate n (some true) ++ [none])

private theorem wp_adapter (hE : E.Good ⊤) (le : x ≤ y) {β} {b : β} {f} {X : List Bool → ω' → ℝ≥0∞} {q n B}
    (guest : Goes (byCalls E) τ (fun D => X (unpack (readWords D.mem (D.aregs 0) n))) ⊤ 0 G
      (Prog.Store.start [(pack q).length] (pack q)).forget ν B) (back : ∀ a ν, f ⟨b⟩ (laid a ++ [none], ν) ≤ X a ν) :
    (adapter b).wp (rawA E τ x y G) y f (commission q n ++ [none], ν) ≤
      (410 * (q.length + 64 * n + 1) : ℕ) * y + B := by
  have good : (rawA E τ x y G).Good (rawAns ⊤) := (good_calledIf (good_callsOnly (adapterFn_le hE))).price y
  rw [adapter, wp_bind, commission, List.append_assoc, List.cons_append]
  grw [wp_fetch le, wp_after_apply, wp_bind, ← List.map_replicate, List.append_assoc, List.singleton_append,
    wp_fetch le]
  refine (add_le_add_right (add_le_add_right (add_le_add_right (?_ : _ ≤
    y + (y * (1 + 64 * n + q.length : ℕ) + ((135 * (64 * n + 1) + 1 : ℕ) * y + B))) _) _) _).trans ?_
  · refine (wp_call le _ _).trans ?_
    rw [List.length_replicate]
    refine add_le_add_right (add_le_add_right ?_ _) y
    refine Goes.ran_le (ν := ν) rfl (guest.of_le (good_byCalls hE) (fun D ν => iSup₂_le ?_) le_rfl)
    rintro _ rfl
    refine iInf₂_le_of_le (length_readWords ..) trivial ?_
    grw [wp_after_apply, wp_bind, wp_send le, wp_charge_apply, back]
    exact le_of_eq (by simp; ring)
  · simp only [← add_assoc, mul_comm y, List.length_replicate, ← add_mul, ← add_one_mul]
    exact add_le_add_left (mul_le_mul_left (by norm_cast; omega) y) B

end

/-! ## The host -/

/-- When the rounds of the host are run. -/
inductive Occasion : Type
  | start | call | port | finish
  deriving DecidableEq

/-- What determines a host: the number of stacks, the codes for the rounds of the host and of the adapter. -/
structure HostSource : Type where
  width : ℕ
  (start call port finish adapting : BinaryTree)

/-- The code for the rounds on an occasion. -/
@[expose] def HostSource.round (s : HostSource) : Occasion → BinaryTree
  | .start => s.start | .call => s.call | .port => s.port | .finish => s.finish

namespace HostSource

variable {Ω Ω' : Type} [Fintype Ω'] [DecidableEq Ω'] (s : HostSource) (xc : Occasion → Ext Ω) (rc : Asm.Code Ω Empty)
  (wid : Ω' → ℕ × ℕ) (names : Ω' → Option Ω) (G : Prog Ω' Empty) (m : ℕ)

/-- The calls of the adapter. -/
abbrev extAdapted : Ext (Adjoin Ω') := fun b =>
    bif b then nativeC { wid, names o := .inl (some o) } G else .call none (.reg 11)

/-- The guest behind the port. -/
@[expose] def adapted : Prog (Adjoin Ω') Empty := hostProgram s.width s.adapting (extAdapted wid G) .skip

/-- The names of the guest that are not handed on are answered. -/
abbrev inner : Wiring Ω Ω' Unit := { wid, names o := (names o).elim (.inr ()) .inl }

/-- The port is answered, and so are the names of the guest that are not handed on. -/
abbrev wiring : Wiring Ω (Adjoin Ω') Occasion :=
  { wid := (·.elim (10, 10) wid), names := (·.elim (.inr .port) fun o => (names o).elim (.inr .call) .inl) }

/-- The names of the guest are handed on as `names` says, the calls of the others are answered; the first text is told
`m`. -/
@[expose] def prog : Prog Ω Empty :=
  servingProgram s.width m s.round xc rc .start .finish (wiring wid names) (s.adapted wid G)

variable {s xc rc wid names G m}

private theorem tame_extAdapted : ∀ b, Tame 20 (extAdapted wid G b)
  | false => .of_check rfl
  | true => tame_nativeC

theorem classical_prog (hx : ∀ a b, (xc a b).Classical) (hr : rc.Classical) (hG : G.Classical) :
    (s.prog xc rc wid names G m).Classical :=
  classical_servingProgram hx hr (classical_hostProgram
    (fun | false => id | true => avoids_nativeC (fun _ => hG) fun _ _ _ => id) trivial)

theorem length_prog (h : ∀ a b, Tame 20 (xc a b)) (hr : Tame 20 rc) (short : rc.length ≤ 1) {z : Occasion → ℕ}
    (rounds : ∀ a, bodyConst s.width (s.round a) ≤ z a) (adapter : bodyConst s.width s.adapting ≤ z .call) :
    let n a := z a + ((xc a false).length + (xc a true).length)
    (s.prog xc rc wid names G m).length ≤ z .call * (m + 2) + n .start + n .finish + n .port + G.length +
      Fintype.card Ω' + ∑ o, (names o).elim (n .call) 1 := by
  intro n
  have adapted := length_hostProgram (w := s.width) (c := s.adapting) (tame_extAdapted (wid := wid) (G := G))
    .skip zero_le
  have := Nat.mul_le_mul_right m (le_bodyConst.trans adapter)
  refine (length_servingProgram h hr short (n := n) fun a => by have := rounds a; simp only [n]; omega).trans ?_
  rw [Fintype.sum_option, Finset.sum_congr (g := fun o => (names o).elim (n .call) 1) rfl fun o _ => by
    cases e : names o <;> simp only [e, Option.elim] <;> rfl]
  simp only [length_nativeC, Asm.Code.length, Bool.cond_true, Bool.cond_false, HostSource.adapted, Option.elim,
    Sum.elim_inr, mul_add] at *
  omega

theorem isHost_guest : Machine.IsHost (s.prog xc rc wid names · m) := by
  refine isHost_served.comp (G := s.adapted wid) ?_
  unfold adapted hostProgram
  exact Sited.isHost (.seq .const (.seq (sited_runC fun | false => .const | true => sited_nativeC) .const))

end HostSource

section
variable {Ω Ω' ω ω' : Type} [Fintype Ω'] [DecidableEq Ω'] {Θ' : QSig Ω' Empty} {wid : Ω' → ℕ × ℕ} {G : Prog Ω' Empty}
  {E : FnT (callSig Θ') ω'} {τ : ℝ≥0∞}

variable (Θ' wid) in
/-- The registers `10` and `11`, which hold `64` and `0`, give the widths of the few names of the guest. -/
structure Narrow : Prop where
  widths : ∀ C : Prog.Store, C.aregs 10 = 64 → C.aregs 11 = 0 →
    ∀ o, C.aregs (wid o).1 = Θ'.inW o ∧ C.aregs (wid o).2 = Θ'.outW o
  short : ∀ o, Θ'.inW o ≤ 64 ∧ Θ'.outW o ≤ 64
  few : Fintype.card Ω' ≤ 5

omit [Fintype Ω'] [DecidableEq Ω'] in
private theorem guestSig_eq {C : Prog.Store} {emb}
    (h : ∀ o, C.aregs (wid o).1 = Θ'.inW o ∧ C.aregs (wid o).2 = Θ'.outW o) :
    Asm.guestSig (fun o => (.reg (wid o).1, .reg (wid o).2)) emb C = Θ' := by
  obtain ⟨_, _, _, _⟩ := Θ'
  simp only [Asm.guestSig, Arity.qsig, QSig.mk.injEq]
  exact ⟨funext fun o => (h o).1, funext fun o => (h o).2, funext nofun, funext nofun⟩

omit [DecidableEq Ω'] in
private theorem Narrow.frame (h : Narrow Θ' wid) : Prog.frameWords Θ'.inW Θ'.outW 0 0 0 ≤ 13 := by
  have one {v} (le : v ≤ 64) : Prog.wt v = 1 := Prog.wt_eq_one (le.trans_lt (by decide))
  have := h.few
  simp only [Prog.frameWords, one (h.short _).1, one (h.short _).2, one (Nat.zero_le _), Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  omega

/-- A classical guest is called on the query. -/
theorem Narrow.gives (h : Narrow Θ' wid) {Θ : QSig Ω Empty} {V : FnT (effSig Θ) ω} {Z : Zone} {names : Ω' → Ω} {S T q n}
    (hV : V.Good ⊤) (hE : E.Good ⊤) (wide : 64 * (q.length + 1) ≤ Z.far) (space : 20 * Prog.wt Z.far ≤ Z.hosted)
    (handed : Wiring.HandsOn (κ := Empty) { wid, names o := .inl (names o) } V τ τ E 0 fun ν (_ : Unit) μ => T ν μ) :
    Z.Gives (nativeC { wid, names o := .inl (names o) } G) q n V τ
      (fun Y μ => τ * (30 * (q.length + n + 1) : ℕ) + ran E τ S T G q n Y μ) (30 * (1 + q.length + n + 1)) S :=
  (gives_nativeC hV hE space handed ⟨le_rfl, le_rfl⟩ (fun _ _ e => by cases e)
    (fun C ten zero => guestSig_eq (h.widths C ten zero)) h.frame (by omega)).mono (fun _ _ => by gcongr; decide)
      (by omega) le_rfl

omit [Fintype Ω'] [DecidableEq Ω'] in
/-- A word is put to a name, and a word comes back. -/
theorem gives_word {Θ : QSig Ω Empty} {V : FnT (effSig Θ) ω} {Z : Zone} {o q n} (hV : V.Good ⊤) (asks : Θ.inW o = 64)
    (tells : Θ.outW o = 64) : Z.Gives (.call o (.reg 11)) (pack q) n V τ (fun Y μ =>
      τ * (30 * ((pack q).length + n + 1) : ℕ) + ⨅ _ : n = 1 ∧ q.length = 64,
        V ⟨.call o, Common.word _ q⟩ (fun a => Y (toWords a)) μ) (30 * (1 + (pack q).length + n + 1)) ⊤ := by
  by_cases fits : n = 1 ∧ q.length = 64
  swap
  · exact fun _ _ _ _ _ _ _ _ _ _ _ _ => .le .top (by simp only [iInf_neg fits, add_top, le_refl])
  obtain ⟨rfl, len⟩ := fits
  have asked := (answers_call (Θ := Θ) (Z := Z) (o := o) (x := Common.word _ q)).finishes (.of_check rfl) _ _ τ hV
  rw [show words (Θ.outW o) = 1 from tells ▸ words_mul 1,
    show toWords (Common.word (Θ.inW o) q) = pack q from (len.trans asks.symm) ▸ word_eq_pack q] at asked
  exact asked.mono (fun Y μ => add_le_add (mul_le_mul_right (Nat.cast_le.2 (by omega)) τ)
    (le_iInf fun _ => (congrFun (val_map ..) μ).le)) (by omega) le_top

private theorem serves_adapter (narrow : Narrow Θ' wid) (hE : E.Good ⊤) : Serves (HostSource.extAdapted wid G) .skip
    (byCalls (portFn E)) τ (callsOnly (adapterFn E τ G)) 0 ⊤ 1 := by
  have good := good_byCalls (good_portFn hE)
  refine .of_gives HostSource.tame_extAdapted (adapterFn_le hE) ?_
  rintro Z (_ | _) q n wide space
  · exact gives_word good rfl rfl
  · refine narrow.gives good hE wide (le_of_add_le_right space) ?_
    rintro o _ ⟨⟩ ν _ _ F i Y rfl
    rw [Pi.zero_apply, zero_add]
    exact add_le_add_right ((iInf_le _ rfl).trans (hE.mono_apply ⟨o, _⟩
      (fun _ _ ν => by exact iInf₂_le_of_le ν rfl (zero_add _).le) ν)) _

variable {w z : ℕ} {κ : Kit} {R : BinaryTree}

/-- The adapter, from a commission on the port. -/
private theorem goes_adapted {ws q n ν B} {X : List Bool → ω' → ℝ≥0∞} (narrow : Narrow Θ' wid) (hE : E.Good ⊤)
    (fits : κ.Fits R w z) (carries : κ.Carries w (unread ws) (rawAns ⊤) (adapter ([], unread ws)))
    (len : ws.length = 1)
    (guest : Goes (byCalls E) τ (fun D => X (unpack (readWords D.mem (D.aregs 0) n))) ⊤ 0 G
      (Prog.Store.start [(pack q).length] (pack q)).forget ν B) :
    Goes (byCalls (portFn E)) τ (fun _ μ => ⨅ (l) (_ : μ.1 = laid l ++ [none]), X l μ.2) ⊤ 0
      (hostProgram w R (HostSource.extAdapted wid G) .skip) (Prog.Store.start [1] ws).forget
      (commission q n ++ [none], ν) (z * τ * (q.length + 64 * n + 1 : ℕ) + B) := by
  have good := good_byCalls (good_portFn hE)
  have serves := serves_adapter (G := G) (τ := τ) narrow hE
  obtain ⟨fast, cheap⟩ := fits.paid τ
  let X' (μ : List Sym × ω') := ⨅ (l) (_ : μ.1 = laid l ++ [none]), X l μ.2
  have spent := wp_adapter (b := (([] : List Bool), unread ws)) (f := fun b μ => ⨅ _ : b.val.1 = [], X' μ) hE fast guest
    fun l _ => iInf_le_of_le rfl (iInf₂_le_of_le l rfl le_rfl)
  have rounds := carries _ inferInstance _ _ _ (fun _ => X') _ _ serves.good (fun _ _ _ => le_rfl) le_rfl
    (Spends.of_le (c := κ.k * (τ * κ.ρ)) ⟨_, good_calledIf serves.good, le_calledIf serves.good, spent⟩ fun b μ => by
      rw [ENNReal.add_iInf (f := fun _ : b.val.1 = [] => X' μ)]
      exact le_iInf fun empty => by rw [empty]; simp)
  rw [placed_tab, fits.code] at rounds
  have run := goes_hostProgram (g := ⊤) (M := ⊤) (M' := ⊤) (F := fun _ => X')
    (Kit.suits (L := 0) (m := 0) (l := ws) (N := 1)) serves good fits.large le_rfl .skip
    fits.dear (fun _ _ => le_top) le_top rfl fun n => add_le_add_right (by rw [add_top]; exact rounds n) _
  rw [show [ws.length, 0] = [1] ++ [0] by rw [len]; rfl, Prog.Store.start_append_zero] at run
  refine ((run.forget good).of_le (x := 0) good (fun _ _ => le_add_left (le_iInf₂ fun _ _ => le_rfl)) le_top).mono ?_
  grw [zero_add, ← cheap]
  generalize κ.k * (τ * κ.ρ) = y at fast ⊢
  grw [fast]
  simp only [← add_assoc, mul_comm _ y, mul_assoc, ← mul_add, ← mul_add_one]
  refine add_le_add_left (mul_le_mul_right ?_ y) B
  rw [len]
  generalize hm : q.length + 64 * n + 1 = m
  norm_cast
  omega

variable {Θ : QSig Ω Empty} {xc : Occasion → Ext Ω} {rc names} [m : Marking (ω → ℝ≥0∞)] {V : FnT (effSig Θ) ω}
  {O : Occasion → FnT outerSig ω} {S : ω' → St → ω → Prop} {φ : ω' → ℝ≥0∞} {X : List Bool → ω' → ℝ≥0∞}
  {F : List Bool → ω → ℝ≥0∞} {τ' x B : ℝ≥0∞} {μ : ω} {Sx N k : ℕ} {input : List Word}

private theorem goes_prog {s : HostSource} {κ : Occasion → Kit} {κ' : Kit} {z : Occasion → ℕ}
    (fits : ∀ a, (κ a).Fits (s.round a) s.width (z a)) (fits' : κ'.Fits s.adapting s.width (z .call))
    (adapts : ∀ ws, κ'.Carries s.width (unread ws) (rawAns ⊤) (adapter ([], unread ws)))
    (port : ∀ σ (u : List Bool), u.length = 64 → (u.headD false = false → σ 0 ≠ []) → (κ .port).Carries s.width
      (σ.put 1 (laid u ++ [none])) (rawAns (G := Unit) ⊤) (charge 64 ⟨portReply σ u⟩))
    (even : z .port = z .call) (hV : V.Good ⊤) (hE : E.Good ⊤) (narrow : Narrow Θ' wid) (hr : Tame 20 rc)
    (hx : ∀ a, Serves (xc a) rc V τ (O a) Sx ⊤ N ∧ Marks (O a)) (dear : τ + x + 200 * (z .call * τ) ≤ τ')
    (empty : ∀ ν σ μ, S ν σ μ → σ 0 = [none]) (handed : (HostSource.inner wid names).HandsOn V τ τ' E φ S)
    (first : (κ .start).worth s.width (z .start) (O .start) τ (started k input)
      (fun b μ => ⨅ (_ : b.val.1.length = 64) (ν) (σ) (q) (n) (_ : b.val.2 = σ.put 0 (commission q n) ∧ S ν σ μ) (B)
        (_ : Goes (byCalls E) τ' (fun D => X (unpack (readWords D.mem (D.aregs 0) n))) ⊤ 0 G
          (Prog.Store.start [(pack q).length] (pack q)).forget ν B),
        z .call * τ' * (q.length + 64 * n + 1 : ℕ) + (φ ν + B)) μ ≤ B)
    (serve : ∀ o q a ν σ μ Y, names o = none → toWords q <+: [a] → S ν σ μ →
      (κ .call).worth s.width (z .call) (O .call) τ (σ.put 1 (laid (bitList a) ++ [none]))
        (replied 1 S φ fun l => Y (Common.word _ l)) μ ≤ φ ν + (x + E ⟨o, q⟩ Y ν))
    (last : ∀ l a ν σ μ, S ν σ μ → (κ .finish).worth s.width (z .finish) (O .finish) τ
      ((σ.put 0 (laid l)).put 1 (laid (bitList (n := 64) a) ++ [none]))
      (fun b μ => z .finish * τ * b.val.1.length + F b.val.1 μ) μ ≤ φ ν + X l ν) :
    Goes V τ (shownBy F) ⊤ 0 (s.prog xc rc wid names G k) (.start [input.length] input) μ
      (z .start * τ * (64 * input.length + k + 200 : ℕ) + (4 * (z .finish * τ) + B)) := by
  let S' (ν : List Sym × ω') (σ' : St) μ := ∃ σ, S ν.2 σ μ ∧ σ' = σ.set 0 ν.1
  have same {ν σ μ} (tied : S ν σ μ) (p) : σ.set 0 (p ++ [none]) = σ.put 0 p := by rw [← empty ν σ μ tied]; rfl
  have kept {ν σ μ} (tied : S ν σ μ) : σ.set 0 [none] = σ := (same tied []).trans St.put_nil
  have good := good_byCalls (good_portFn hE)
  have spare {v y y' : ℝ≥0∞} {ν} (le : y ≤ 65 * v + (φ ν + (x + y'))) :
      v * (65 * 1 + 3 : ℕ) + y ≤ φ ν + (x + 200 * v + y') := by
    grw [le, show (200 : ℝ≥0∞) = 133 + 67 by norm_num, add_mul, ← le_self_add (b := 67 * _)]
    exact le_of_eq (by push_cast; ring)
  refine (goes_served (x := HostSource.wiring wid names) (L := 1) (S := S') (φ := fun ν => φ ν.2)
    (X := fun _ μ => ⨅ (l) (_ : μ.1 = laid l ++ [none]), 4 * (z .finish * τ) + X l μ.2) fits hV (good_portFn hE) hr hx
    ⟨fun C ten zero => guestSig_eq fun
      | none => ⟨ten, ten⟩
      | some o => narrow.widths C ten zero o, fun | none, _, _ => ⟨le_rfl, le_rfl⟩ | some o, _, _ => narrow.short o⟩
    ((add_assoc ..).ge.trans dear) ?handed
    ((Kit.worth_le_add (c := 4 * (z .finish * τ)) ?first).trans (add_le_add_right first _)) ?serve ?last).mono ?_
  case handed =>
    rintro (_ | o) o₀ named ⟨p, ν⟩ _ μ F i Y ⟨σ, tied, rfl⟩
    · cases named
    simp only [portFn, ENNReal.add_iInf]
    refine le_iInf ?_
    rintro rfl
    refine le_trans (add_le_add_right (hV.mono_apply _ (fun _ _ μ => le_iInf₂ fun ν tied => ?_) μ) _)
      (handed o o₀ (by cases e : names o <;> simp only [e, Option.elim] at named ⊢ <;> cases named; rfl) ν σ μ F i
        (fun D ν => Y D ([none], ν)) tied)
    exact iInf₂_le_of_le ([none], ν) ⟨σ, tied, rfl⟩ le_rfl
  case first =>
    intro b μ
    simp only [ENNReal.add_iInf]
    refine le_iInf fun len => le_iInf fun ν => le_iInf fun σ => le_iInf₂ fun q n => le_iInf fun ⟨left, tied⟩ =>
      le_iInf₂ fun B guest => iInf_le_of_le len (iInf₂_le_of_le (commission q n ++ [none], ν)
        ⟨σ, tied, by rw [left, same tied]⟩ ((add_le_add_right (iInf₂_le _ (goes_adapted
          (X := fun l ν => 4 * (z .finish * τ) + X l ν) narrow hE fits' (adapts _) (by rw [length_pack, len])
          (guest.of_le (good_byCalls hE) (fun _ _ => le_rfl) le_rfl))) _).trans_eq (by ring)))
  case serve =>
    rintro o a q ws ⟨p, ν⟩ _ μ Y named len asked ⟨σ, tied, rfl⟩
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 len
    rw [unpack_cons, show unpack [] = [] from rfl, List.append_nil]
    obtain _ | o := o
    · cases named
      obtain rfl : q = u := List.singleton_injective ((toWords_single q ▸ asked).eq_of_length rfl)
      obtain top | ⟨full, len, p', left, le⟩ := portFn_reply (E := E) q σ p ν Y
      · exact le_top.trans (le_add_left (le_add_left top.ge))
      refine even ▸ spare ((Kit.worth_le (port _ _ (length_bitList q) full) (.charge (hx _).1.good)).trans
        (add_le_add (by norm_num) ?_))
      exact iInf_le_of_le len (iInf₂_le_of_le (p', ν) ⟨σ, tied, left⟩ (add_le_add_right (le_add_left le) _))
    obtain ⟨served, rfl⟩ : names o = none ∧ a = .call := by
      cases e : names o <;> simp only [e, Option.elim] at named <;> cases named; exact ⟨rfl, rfl⟩
    simp only [portFn, ENNReal.add_iInf]
    refine le_iInf ?_
    rintro rfl
    rw [kept tied]
    exact spare ((Kit.worth_le_add (c := 0) fun b μ => le_add_left (iInf_mono fun len => le_iInf₂ fun ν tied =>
      iInf₂_le ([none], ν) ⟨_, tied, (kept tied).symm⟩)).trans
        (add_le_add zero_le (serve o q u ν σ μ (fun a ν => Y a ([none], ν)) served asked tied)))
  case last =>
    rintro ws ⟨p, ν⟩ _ μ len ⟨σ, tied, rfl⟩
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 len
    simp only [ENNReal.add_iInf]
    refine le_iInf₂ ?_
    rintro l rfl
    rw [same tied, unpack_cons, show unpack [] = [] from rfl, List.append_nil]
    exact (add_le_add_right (last l a ν σ μ tied) _).trans_eq (by push_cast; ring)
  have entry : Prog.entryCost (ported Θ').inW (ported Θ').outW 0 1 1 0 1 + 1 ≤ 100 := by
    have := narrow.frame
    simp only [Prog.entryCost, Prog.frameWords, Fintype.sum_option, Option.elim, Prog.wt_eq_one (show 64 < _ by decide),
      Prog.wt_eq_one (show 1 < _ by decide), Prog.wt_eq_one (show 0 < _ by decide)] at this ⊢
    omega
  have one : τ ≤ z .start * τ := le_mul_of_one_le_left' (Nat.one_le_cast.2 ((fits .start).rate_le.elim le_trans))
  grw [entry, ← add_assoc, mul_le_mul_left one, ← mul_add]
  exact add_le_add_left (mul_le_mul_right (by norm_cast; omega) _) _

end

/-- The host of a guest `G`, which need not halt. The text `t₀` turns the input into a commission for the adapter, the
texts `t₁` answer the calls of `G` that are not handed on, the texts `t₂` turn the result into the output; they work on
the stacks as the last one left them, and leave the stack `0` to the port. An event takes `z a` steps on the occasion
`a`. `S` ties the state of `E` to the stacks and to the state of `V`; the difference of the prices `τ ≤ τ'` of a step
and the savings `φ` pay for the answers. -/
theorem exists_host {ι ι₁ ι₂ : Type} {sz : Occasion → ι → ℕ} {π₁ : ι₁ → ι} {π₂ : ι₂ → ι} {input : ι → List Word}
    {told : ι → ℕ} {σ₁ σ₂}
    {G₀ : ι → Type} {G₁ : ι₁ → Type} {G₂ : ι₂ → Type} {ans₀ ans₁ ans₂}
    {t₀ : ∀ i, Alg (rawSig (G₀ i)) (Hid (List Bool × St))} {t₁ : ∀ j, Alg (rawSig (G₁ j)) (Hid (List Bool × St))}
    {t₂ : ∀ j, Alg (rawSig (G₂ j)) (Hid (List Bool × St))}
    (h₀ : InFrame (bare (sz .start)) (fun _ => []) (fun _ => ⊤)
      (fun i => started (told i) (input i)) ans₀ (fun _ b => b.val.leaves) t₀)
    (h₁ : InFrame (bare fun j => sz .call (π₁ j)) (fun _ => []) (fun _ => ⊤) σ₁ ans₁ (fun _ b => b.val.leaves) t₁)
    (h₂ : InFrame (bare fun j => sz .finish (π₂ j)) (fun _ => []) (fun _ => ⊤) σ₂ ans₂ (fun _ b => b.val.leaves) t₂) :
    ∃ᵈ (s : HostSource) (C : ℕ), ∀ i (z : Occasion → ℕ), (∀ a, (sz a i + 2) ^ C ≤ z a) → z .port = z .call →
      (∀ a, bodyConst s.width (s.round a) ≤ z a) ∧ bodyConst s.width s.adapting ≤ z .call ∧
      ∃ ρ : Occasion → ℕ, (∀ a, 1 ≤ ρ a ∧ ρ a ≤ z a) ∧
      ∀ (Ω Ω' ω ω' : Type) (_ : Fintype Ω') (_ : DecidableEq Ω') (Θ : QSig Ω Empty) (Θ' : QSig Ω' Empty) xc rc wid names
        (G : Prog Ω' Empty) (_ : Marking (ω → ℝ≥0∞)) (V : FnT (effSig Θ) ω) (O : Occasion → FnT outerSig ω)
        (E : FnT (callSig Θ') ω') (S : ω' → St → ω → Prop) φ (X : List Bool → ω' → ℝ≥0∞) (F : List Bool → ω → ℝ≥0∞)
        (τ τ' x B : ℝ≥0∞) μ Sx N, V.Good ⊤ → E.Good ⊤ → Narrow Θ' wid → Tame 20 rc →
        (∀ a, Serves (xc a) rc V τ (O a) Sx ⊤ N ∧ Marks (O a)) → τ + x + 200 * (z .call * τ) ≤ τ' →
        (∀ ν σ μ, S ν σ μ → σ 0 = [none]) → (HostSource.inner wid names).HandsOn V τ τ' E φ S →
        Spends (O .start) (τ * ρ .start) (z .start * τ) (ans₀ i) (t₀ i) (fun b μ => ⨅ (_ : b.val.1.length = 64) (ν) (σ)
          (q) (n) (_ : b.val.2 = σ.put 0 (commission q n) ∧ S ν σ μ) (B) (_ : Goes (byCalls E) τ'
            (fun D => X (unpack (readWords D.mem (D.aregs 0) n))) ⊤ 0 G
            (Prog.Store.start [(pack q).length] (pack q)).forget ν B),
          z .call * τ' * (q.length + 64 * n + 1 : ℕ) + (φ ν + B)) μ B →
        (∀ o q a ν σ μ Y, names o = none → toWords q <+: [a] → S ν σ μ → E ⟨o, q⟩ Y ν = ⊤ ∨ ∃ j, π₁ j = i ∧
          σ₁ j = σ.put 1 (laid (bitList a) ++ [none]) ∧ Spends (O .call) (τ * ρ .call) (z .call * τ) (ans₁ j) (t₁ j)
            (replied 1 S φ fun l => Y (Common.word _ l)) μ (φ ν + (x + E ⟨o, q⟩ Y ν))) →
        (∀ l a ν σ μ, S ν σ μ → ∃ j, π₂ j = i ∧ σ₂ j = (σ.put 0 (laid l)).put 1 (laid (bitList (n := 64) a) ++ [none]) ∧
          Spends (O .finish) (τ * ρ .finish) (z .finish * τ) (ans₂ j) (t₂ j)
            (fun b μ => z .finish * τ * b.val.1.length + F b.val.1 μ) μ (φ ν + X l ν)) →
        Goes V τ (shownBy F) ⊤ 0 (s.prog xc rc wid names G (told i)) (.start [(input i).length] (input i)) μ
          (z .start * τ * (64 * (input i).length + told i + 200 : ℕ) + (4 * (z .finish * τ) + B)) := by
  obtain ⟨w₀, kit₀⟩ := exists_kit (sz := sz .start) (π := id) h₀
  obtain ⟨w₁, kit₁⟩ := exists_kit (sz := sz .call) (π := π₁) h₁
  obtain ⟨w₂, kit₂⟩ := exists_kit (sz := sz .finish) (π := π₂) h₂
  obtain ⟨w₃, kit₃⟩ := exists_kit (sz := sz .port) (π := fun p : ι × {p : St × List Bool //
    p.2.length = 64 ∧ (p.2.headD false = false → p.1 0 ≠ [])} => p.1)
    (inFrame_portReply (fun p => p.2.2.1) fun p => p.2.2.2)
  obtain ⟨w₄, kit₄⟩ := exists_kit (sz := sz .call) (π := fun p : ι × List Word => p.1)
    (inFrame_adapter (ws := fun p : ι × List Word => p.2))
  let w := 2 + (w₀ + w₁ + w₂ + w₃ + w₄)
  obtain ⟨r₀, _, bound₀, kit₀⟩ := kit₀ w (by omega)
  obtain ⟨r₁, _, bound₁, kit₁⟩ := kit₁ w (by omega)
  obtain ⟨r₂, _, bound₂, kit₂⟩ := kit₂ w (by omega)
  obtain ⟨r₃, _, bound₃, kit₃⟩ := kit₃ w (by omega)
  obtain ⟨r₄, _, bound₄, kit₄⟩ := kit₄ w (by omega)
  obtain ⟨C₀, late₀⟩ := bound₀.late
  obtain ⟨C₁, late₁⟩ := bound₁.late
  obtain ⟨C₂, late₂⟩ := bound₂.late
  obtain ⟨C₃, late₃⟩ := bound₃.late
  obtain ⟨C₄, late₄⟩ := bound₄.late
  let s : HostSource := ⟨w, r₀, r₁, r₃, r₂, r₄⟩
  refine ⟨s, C₀ + C₁ + C₂ + C₃ + C₄, fun i z large even => ?_⟩
  obtain ⟨κ₀, fits₀, run₀⟩ := kit₀ i _ ((late₀ _ (by omega) i).trans (large .start))
  obtain ⟨κ₁, fits₁, run₁⟩ := kit₁ i _ ((late₁ _ (by omega) i).trans (large .call))
  obtain ⟨κ₂, fits₂, run₂⟩ := kit₂ i _ ((late₂ _ (by omega) i).trans (large .finish))
  obtain ⟨κ₃, fits₃, run₃⟩ := kit₃ i _ ((late₃ _ (by omega) i).trans (large .port))
  obtain ⟨κ₄, fits₄, run₄⟩ := kit₄ i _ ((late₄ _ (by omega) i).trans (large .call))
  let κ : Occasion → Kit := fun | .start => κ₀ | .call => κ₁ | .finish => κ₂ | .port => κ₃
  have fits a : (κ a).Fits (s.round a) w (z a) := by cases a; exacts [fits₀, fits₁, fits₃, fits₂]
  refine ⟨fun a => le_of_add_le_right (fits a).event, le_of_add_le_right fits₄.event,
    fun a => (κ a).ρ, fun a => (fits a).rate_le, ?_⟩
  intro Ω Ω' ω ω' _ _ Θ Θ' xc rc wid names G m V O E S φ X F τ τ' x B μ Sx N hV hE narrow hr hx dear empty handed first
    serve last
  refine goes_prog (s := s) (κ := κ) fits fits₄ (fun ws => run₄ (i, ws) rfl)
    (fun σ u len full => run₃ (i, ⟨(σ, u), len, full⟩) rfl) even hV hE narrow hr hx dear empty handed
    (Kit.worth_le (run₀ i rfl) first) (fun o q a ν σ μ Y served asked tied => ?_) fun l a ν σ μ tied => ?_
  · obtain top | ⟨j, here, laidOut, spends⟩ := serve o q a ν σ μ Y served asked tied
    exacts [le_top.trans (le_add_left (le_add_left top.ge)), Kit.worth_le (laidOut ▸ run₁ j here) spends]
  · obtain ⟨j, here, laidOut, spends⟩ := last l a ν σ μ tied
    exact Kit.worth_le (laidOut ▸ run₂ j here) spends

end QL.Tape
