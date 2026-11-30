/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Stacks.World
import QL.Host.Stacks.Given
public import QL.Host.Stacks.Valued
import QL.Host.Device.Input
import QL.Data.Basic.Prefix
import QL.Prob.Uniform.Words

/-! # The program of the host in the trusted formats, and what calls to the outside are worth -/

public section

open scoped ENNReal

namespace QL.Tape

open QL.BinaryTree Alg Crypto Crypto.Comp ITree

variable {Ω ω G : Type} {Θ : QSig Ω Empty} {X : Outside Θ} {V : FnT (effSig Θ) ω} {τ x : ℝ≥0∞}

theorem Returns.unique {A : Prog Ω Empty} {q n t t' T T' S S'} (h : Returns A Θ q n t T S)
    (h' : Returns A Θ q n t' T' S') : t = t' :=
  (h.mono (le_max_left T T') (le_max_left S S')).tried.symm.trans (h'.mono (le_max_right ..) (le_max_right ..)).tried

theorem classical_coinWords (ar : Arity Ω Empty) (n : ℕ) : (coinWords ar n).Classical := by
  induction n with
  | zero => trivial
  | succ n ih => exact fun _ => classical_map.2 ih

theorem length_coinWords (ar : Arity Ω Empty) {n es ws} (p : (coinWords ar n).Path es ws) : ws.length = n := by
  induction n generalizing es ws with
  | zero => obtain ⟨-, rfl⟩ := path_done.1 p; rfl
  | succ n ih =>
    obtain ⟨_, _, -, p⟩ := path_ask.1 p
    obtain ⟨_, p', rfl⟩ := path_map.1 p
    exact congrArg (· + 1) (ih p')

open Classical in
/-- Kind `true`: the program `A` in time `N` and space `S`, the copy of its input aside; kind `false`: `coins`, if
`c`. -/
@[expose] noncomputable def given (A : Prog Ω Empty) (Θ : QSig Ω Empty) (N S : ℕ)
    (coins : ℕ → Comp Θ (List Crypto.Word)) (c : Prop) : Outside Θ where
  run b q n := if b then if h : ∃ t T S, Returns A Θ (pack q) n t T S then h.choose else .done [] else coins n
  ok b q n := if b then ∃ t, ∃ T ≤ N, Returns A Θ (pack q) n t T (S + (pack q).length)
    else c ∧ q = []
  time b q n := if b then sInf {T | ∃ t, Returns A Θ (pack q) n t T (S + (pack q).length)}
    else 0

section
variable {A : Prog Ω Empty} {N S : ℕ} {coins : ℕ → Comp Θ (List Crypto.Word)} {c : Prop} {q n t T}

theorem Returns.given (h : Returns A Θ (pack q) n t T (S + (pack q).length)) (le : T ≤ N) :
    (given A Θ N S coins c).ok true q n ∧ (given A Θ N S coins c).run true q n = t ∧
      (given A Θ N S coins c).time true q n ≤ T :=
  have e : ∃ t T S, Returns A Θ (pack q) n t T S := ⟨_, _, _, h⟩
  ⟨⟨_, _, le, h⟩, (dite_eq_left e).trans (have ⟨_, _, h'⟩ := e.choose_spec; h'.unique h), Nat.sInf_le ⟨_, h⟩⟩

theorem time_given : ∀ b q n, (given A Θ N S coins c).ok b q n → (given A Θ N S coins c).time b q n ≤ N
  | true, _, _, ⟨_, _, le, h⟩ => (h.given (coins := coins) (c := c) le).2.2.trans le
  | false, _, _, _ => Nat.zero_le _

theorem returns_given (ok : (given A Θ N S coins c).ok true q n) : Returns A Θ (pack q) n
    ((given A Θ N S coins c).run true q n) ((given A Θ N S coins c).time true q n)
    (S + (pack q).length) :=
  have ⟨_, T, _, h⟩ := ok
  have ⟨_, h⟩ := Nat.sInf_mem
    (s := {T | ∃ t, Returns A Θ (pack q) n t T (S + (pack q).length)}) ⟨T, _, h⟩
  (h.given (time_given _ _ _ ok)).2.1 ▸ h

end

theorem lends_given_det (A : Prog Empty Empty) (N S : ℕ) :
    Lends (extDet A.tame) (given A noOracle N S (fun _ => .done []) False) S := lends_det fun
  | true, _, _, ok => ⟨rfl, (returns_given ok).tame⟩
  | false, _, _, ok => ok.1.elim

theorem lends_given_coin (A : CoinProgram) (N S : ℕ) :
    Lends (extLend A.tame) (given A coinQ N S (coinWords .empty) True) S :=
  lends_coin A.classical_tame (fun _ _ _ => rfl) fun _ _ ok => (returns_given ok).tame.tried.symm

/-- The answers have the length asked for and are `good`. -/
@[expose] def rawAns (good : G → List Bool → Prop) : AllowedAnswers (rawSig G) := fun (q : G × Raw) (a : List Bool) =>
  a.length = 64 * q.2.2.1 ∧ good q.1 a

/-- The value of the calls with `P`; nothing is claimed beyond an answer that is not `good`. -/
@[expose] noncomputable def calledIf (O : FnT outerSig ω) (τ : ℝ≥0∞) (P : G → Raw → Prop)
    (good : G → List Bool → Prop) :
    FnT (rawSig G) ω :=
  fun (q : G × Raw) f μ => ⨅ _ : P q.1 q.2, called O τ q.2 (fun a μ => ⨅ _ : good q.1 a, f a μ) μ

variable (X V τ) in
/-- The same for the outside `X`. -/
noncomputable abbrev rawVal : (G → Raw → Prop) → (G → List Bool → Prop) → FnT (rawSig G) ω :=
  calledIf (X.worth V τ) τ

variable {P : G → Raw → Prop} {good : G → List Bool → Prop} {O : FnT outerSig ω}

theorem good_calledIf (hO : O.Good ⊤) : (calledIf O τ P good).Good (rawAns good) := by
  refine .of_apply fun (g, r) f f' c e μ => ?_
  simp only [calledIf, called, ENNReal.add_iInf]
  refine iInf_mono fun p => ?_
  rw [add_left_comm]
  refine add_le_add_right (hO.le_apply _ _ _ _ (fun ws _ μ => ?_) μ) _
  simp only [ENNReal.add_iInf]
  exact iInf_mono fun whole => iInf_mono fun allowed => e _ ⟨by rw [length_unpack, whole], allowed⟩ μ

theorem le_calledIf (hO : O.Good ⊤) (g q f μ) : called O τ q f μ ≤ calledIf O τ P good (g, q) f μ :=
  le_iInf fun _ => add_le_add_right
    (hO.mono_apply _ (fun _ _ _ => iInf_mono fun _ => le_iInf fun _ => le_rfl) μ) _

theorem good_rawVal (hV : V.Good ⊤) : (rawVal X V τ P good).Good (rawAns good) := good_calledIf (X.good_worth hV τ)

theorem le_rawVal (hV : V.Good ⊤) (g q f μ) : rawFn X V τ q f μ ≤ rawVal X V τ P good (g, q) f μ :=
  le_calledIf (X.good_worth hV τ) ..

variable {_ : Marking (ω → ℝ≥0∞)}

theorem wp_shortCall {γ : Type} {E : FnT (rawSig G) ω} (g : G) (r : Raw) (φ : List Bool → γ) (f μ) :
    (shortCall g r φ).wp (E.price x) x f μ = x + E (g, r) (fun a μ => x + f (φ a) μ) μ := by
  refine congrArg (x + E (g, r) · μ) (funext₂ fun a μ => (wp_charge_apply ..).trans ?_)
  rw [Nat.cast_zero, zero_add, one_mul]

/-- Coins cost what their number says. -/
theorem coin_le (hV : V.Good ⊤) (le : τ ≤ x) {g n} (p : P g (false, n, [])) (any : ∀ a, good g a)
    (ok : X.ok false [] n) (time : X.time false [] n = 0)
    (whole : ∀ es ws, (X.run false [] n).Path es ws → ws.length = n) (f μ) :
    (coinServe g n).wp ((rawVal X V τ P good).price x) x f μ ≤ (64 * n + 3 : ℕ) * x +
      val V (X.run false [] n) (fun ws => f fun i => (unpack ws).getD (64 * i) false) μ := by
  rw [coinServe, wp_shortCall]
  refine (add_le_add_right ((iInf_le _ p).trans (((rawFn_eq ..).trans_le (iInf_le _ ok)).trans
    (add_le_add (mul_le_mul_left le _) (val_le hV (fun _ _ path _ => iInf₂_le (whole _ _ path) (any _)) μ))))
      _).trans_eq ?_
  simp only [time, List.length_nil]
  push_cast
  ring

variable {α β : Type} [Enc α] [Enc β] [Enc.Injective β]

theorem sure_progServe {g k} {q : α × UnaryNumber} {ok : β → Prop}
    (h : ∀ a, good g a → ∃ y, ok y ∧ true :: (enc y).prefixCode <+: a) : (progServe g k β q).Sure (rawAns good) ok := by
  intro y o
  obtain ⟨a, o, o'⟩ := out_bind.1 (out_after.1 o)
  obtain ⟨y', hy, e⟩ := h a o.2
  rw [dite_eq_left ⟨y', e⟩] at o'
  exact ((out_charge.1 o').trans (eq_of_marked_prefix
    (Exists.choose_spec (p := fun y : β => true :: (enc y).prefixCode <+: a) ⟨y', e⟩) e)).symm ▸ hy

/-- A call of a given program costs its time, and work that is linear in the query. -/
theorem call_le (hV : V.Good ⊤) (le : τ ≤ x) {g k} {q : α × UnaryNumber} (p : P g (progCall k q))
    (ok : X.ok k (enc q.1).prefixCode (progCall k q).2.1) {T : ℕ}
    (time : X.time k (enc q.1).prefixCode (progCall k q).2.1 ≤ T) {γ : Type} {next : List Bool → Alg (rawSig G) γ}
    {f} {F : List Bool → ω → ℝ≥0∞}
    (read : ∀ a μ, good g a → (next a).wp ((rawVal X V τ P good).price x) x f μ ≤
      (1000 * leafCount q + 1 : ℕ) * x + F a μ) (μ) :
      (after (1000 * leafCount q) ((ask (rawQ g (progCall k q))).bind next)).wp ((rawVal X V τ P good).price x) x f μ ≤
      (1100 * ((seg (enc q)).length + 1) : ℕ) * x + (τ * T + val V (X.run k (enc q.1).prefixCode (progCall k q).2.1)
        (fun ws μ => ⨅ (_ : ws.length = (progCall k q).2.1) (_ : good g (unpack ws)), F (unpack ws) μ) μ) := by
  have len : (progCall k q).2.1 + (enc q.1).prefixCode.length + 2 = 2 * leafCount q := length_progCall k q
  rw [wp_after_apply]
  refine (add_le_add_right (add_le_add_right ((iInf_le _ p).trans (((rawFn_eq ..).trans_le (iInf_le _ ok)).trans
    (add_le_add_right (val_le (c := (1000 * leafCount q + 1 : ℕ) * x)
        (g := fun ws μ => ⨅ (_ : ws.length = (progCall k q).2.1)
      (_ : good g (unpack ws)), F (unpack ws) μ) hV (fun _ ws _ μ => ?_) μ) _))) _) _).trans ?_
  · simp only [ENNReal.add_iInf]
    exact iInf₂_mono fun _ p => read _ μ p
  · rw [Nat.cast_add _ (X.time ..), mul_add, length_seg]
    calc _ ≤ ((1000 * leafCount q : ℕ) + 1) * x +
      (x + ((x * (1 + 64 * (progCall k q).2.1 + (enc q.1).prefixCode.length : ℕ) + τ * T) +
          ((1000 * leafCount q + 1 : ℕ) * x + _))) := by gcongr <;> first | exact le_rfl | exact time
      _ = (2000 * leafCount q + 3 + (1 + 64 * (progCall k q).2.1 + (enc q.1).prefixCode.length) : ℕ) * x +
        (τ * T + _) := by
          push_cast
          ring_nf
          rfl
      _ ≤ _ := add_le_add_left (mul_le_mul_left (Nat.cast_le.2 (by unfold leafCount at *; omega)) _) _

theorem prog_le (hV : V.Good ⊤) (le : τ ≤ x) {g k} {q : α × UnaryNumber} (p : P g (progCall k q))
    (ok : X.ok k (enc q.1).prefixCode (progCall k q).2.1) {T : ℕ}
    (time : X.time k (enc q.1).prefixCode (progCall k q).2.1 ≤ T)
    (out : ∀ a, good g a → ∃ y : β, true :: (enc y).prefixCode <+: a) (f μ) :
    (progServe g k β q).wp ((rawVal X V τ P good).price x) x f μ ≤ (1100 * ((seg (enc q)).length + 1) : ℕ) * x +
      (τ * T +
      val V (X.run k (enc q.1).prefixCode (progCall k q).2.1) (fun ws μ =>
        ⨅ (_ : ws.length = (progCall k q).2.1) (_ : good g (unpack ws)), said (f · μ) (unpack ws)) μ) := by
  refine call_le hV le p ok time (F := fun a μ => said (f · μ) a) (fun a μ p => ?_) μ
  rw [dite_eq_left (out _ p), wp_charge_apply, Nat.cast_succ]
  exact add_le_add_right (le_iInf₂ fun y e => by rw [eq_of_marked_prefix (out _ p).choose_spec e]) _

/-- The first bits of fair coins are fair. -/
theorem val_fair_coins (n : ℕ) (f : (Fin n → Bool) → ℝ≥0∞) :
    val fair (coinWords .empty n) (fun ws _ => f fun i => (unpack ws).getD (64 * i) false) () =
      ∑' b, PMF.uniformOfFintype (Fin n → Bool) b * f b := by
  induction n with
  | zero =>
    rw [tsum_eq_single default fun _ h => (h (Subsingleton.elim ..)).elim, PMF.uniformOfFintype_apply,
      Fintype.card_unique, Nat.cast_one, inv_one, one_mul]
    exact congrArg f (Subsingleton.elim ..)
  | succ n ih =>
    rw [tsum_uniform (Fin.consEquiv fun _ => Bool), ← tsum_low_bit]
    refine tsum_congr fun a => congrArg _ ((congrFun (val_map ..) _).trans (.trans ?_ (ih _)))
    congr 1
    funext ws _
    congr 1
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;>
      simp [getD_unpack, -List.getD_eq_getElem?_getD, Fin.consEquiv, List.getD_cons_zero, List.getD_cons_succ]

end QL.Tape

/-! ## The program of the host in the trusted formats -/

namespace QL.Tape

open QL.BinaryTree Alg Crypto Crypto.Comp ITree

variable {Ω ω : Type} {Θ : QSig Ω Empty} {P : Prog Ω Empty} {input : List Crypto.Word} {M : ℕ}
  {V : FnT (effSig Θ) ω}

theorem wordsOf_eq {α : Type} [Enc α] (x : α) : wordsOf x = pack (enc x).prefixCode :=
  bitsOf_eq x ▸ (rfl : wordsOf x = pack (bitsOf x))

theorem bitSize_eq {α : Type} [Enc α] (x : α) : bitSize x = (enc x).prefixCode.length :=
  congrArg List.length (bitsOf_eq x)

theorem bitSize_lt_two_mul {α : Type} [Enc α] {x : α} {n : ℕ} (short : leafCount x ≤ n) : bitSize x < 2 * n :=
  (length_bitsOf x).trans_le (Nat.mul_le_mul_left 2 short)

protected theorem _root_.QL.Fit.bitSize {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i} {M : Γ.ι → ℕ∞}
    (h : Fit Γ M fun i => leafCount (x i)) : Fit Γ M fun i => bitSize (x i) :=
  (h.mul (.const 2)).of_le fun _ => length_bitsOf_le _

/-- The numbers of a host: the small machine takes `U` steps for a round and the space `T`; the stacks are linear in
`m`. -/
structure Sizes : Type where
  (w J U T len : ℕ)
  input : List Crypto.Word
  (m N SA : ℕ)

namespace Sizes

variable (a : Sizes)

/-- The height of the stacks. -/
@[expose] def Y : ℕ := (a.J + 64) * (a.m + 1) + 2

/-- The commands for a round. -/
@[expose] def rate : ℕ := a.U + 5000

/-- The layout of the memory. -/
@[expose] def dims : Dims := ⟨a.w, a.Y, a.rate * (1 + a.Y + a.N), a.SA, 0, a.input, 0, 0, a.input⟩

/-- The steps for a round. -/
@[expose] def round : ℕ := a.rate * a.dims.unit + 10

/-- The steps for an event. -/
@[expose] def event : ℕ := a.J * a.round + (a.round + a.len)

private theorem round_le : 5000 ≤ a.rate ∧ 10 * a.rate ≤ a.round ∧ a.round ≤ a.rate * (20 * (a.w + 1)) := by
  have large : 5000 ≤ a.rate := le_add_self
  have unit : a.dims.unit = 10 * (a.w + 1) := rfl
  rw [round, unit]
  refine ⟨large, by nlinarith, ?_⟩
  nlinarith [Nat.mul_le_mul_right a.w large]

private theorem le_rounds : a.rate * (1 + a.dims.Y) + 30 * a.N ≤ a.dims.N := by
  simp only [dims]
  nlinarith [Nat.mul_le_mul_right a.N a.round_le.1]

private theorem suits (short : a.input.length ≤ a.m) : a.dims.Suits a.SA :=
  ⟨by simp only [dims, Y]; nlinarith, by simp only [dims, Y, Nat.add_mul]; omega, le_rfl⟩

/-- The steps for an event do not depend on the long length `m`; the space is linear in `m` and in the length of a
pointer. -/
private theorem exists_bound {Γ : Ctx} {a : Γ.ι → Sizes} {w : ℕ} (hw : ∀ p, (a p).w = w)
    (hJ : PBd Γ fun p => (a p).J) (hU : PBd Γ fun p => (a p).U) (hT : PBd Γ fun p => (a p).T)
    (hlen : PBd Γ fun p => (a p).len)
    (short : ∀ p, (a p).input.length ≤ (a p).m) : Γ.Bdd fun p q => 6 * (a p).event ≤ q ∧
      (a p).event + ((a p).T + (a p).dims.room) ≤ ((a p).m + ((a p).m + (a p).N).log2 + 1) * q + 3 * (a p).SA := by
  have cost : PBd Γ fun p => (a p).rate := hU.add (.const _)
  have height : Fit Γ (fun p => (a p).m) fun p => (a p).Y := .add (.scale (by poly)) (.const 2)
  have top : Fit Γ (fun p => (a p).m) fun p => (a p).dims.top :=
    (Fit.refl.add ((height.mul (.const (w + 4))).add (.const (w + 70)))).of_le fun p => by
      have := short p
      simp only [Dims.top, Dims.row, dims, hw, Y, Nat.add_mul]; omega
  obtain ⟨H, hH, high⟩ := top.exists_nat
  have unit p : (a p).dims.unit = 10 * (w + 1) := hw p ▸ rfl
  have rounds : Fit Γ (fun p => ((a p).m + (a p).N : ℕ)) fun p => (a p).dims.N :=
    (((Fit.const 1).add (height.mono_le fun _ => Nat.cast_le.2 (Nat.le_add_right ..))).add
      (.of_nat_le fun _ => by omega)).mul cost
  obtain ⟨R, hR, many⟩ := rounds.exists_nat
  let K p := H p + 2 ^ 64 * (R p * (10 * (w + 1)))
  have far p : (a p).dims.far ≤ K p * ((a p).m + (a p).N + 1) :=
    calc _ ≤ H p * ((a p).m + (a p).N + 1) + 2 ^ 64 * (R p * ((a p).m + (a p).N + 1) * (10 * (w + 1))) :=
          add_le_add ((high p).trans (by gcongr; omega)) (by rw [unit]; gcongr; exact many p)
      _ = _ := by ring
  have digits : PBd Γ fun p => (K p).size := (hH.add ((PBd.const _).mul (hR.mul (.const _)))).lg
  have pointer p : Prog.wt (a p).dims.far ≤ ((K p).size + 2) * (((a p).m + (a p).N).log2 + 1) := by
    have := Nat.log2_le_add (far p)
    rw [Prog.wt_eq_log2]
    nlinarith [Nat.div_le_self (a p).dims.far.log2 64]
  have round : PBd Γ fun p => (a p).round :=
    ((cost.mul (.const (10 * (w + 1)))).add (.const 10)).of_le fun p => by rw [Sizes.round, unit]
  have event : PBd Γ fun p => (a p).event := (hJ.mul round).add (round.add hlen)
  let Z p := (a p).event + (a p).T + 11 * H p + 4 * (w + 30) * ((K p).size + 2)
  refine ⟨fun p => Z p + 6 * (a p).event, by poly [Z], fun p => ⟨le_add_self, ?_⟩⟩
  generalize hl : ((a p).m + (a p).N).log2 = l
  calc _ ≤ (a p).event + ((a p).T + (a p).SA + 11 * (H p * ((a p).m + 1)) +
          4 * ((w + 30) * (((K p).size + 2) * (l + 1)))) := by
        simp only [Dims.room, Dims.pointers, show (a p).dims.w = w from hw p, ← add_assoc]
        gcongr
        exacts [le_rfl, high p, hl ▸ pointer p]
    _ ≤ ((a p).event + (a p).T) * ((a p).m + l + 1) + 11 * (H p * ((a p).m + l + 1)) +
          4 * ((w + 30) * (((K p).size + 2) * ((a p).m + l + 1))) + 3 * (a p).SA := by
        have one : (a p).event + (a p).T ≤ ((a p).event + (a p).T) * ((a p).m + l + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        have cells : H p * ((a p).m + 1) ≤ H p * ((a p).m + l + 1) := by gcongr; omega
        have words : (w + 30) * (((K p).size + 2) * (l + 1)) ≤ (w + 30) * (((K p).size + 2) * ((a p).m + l + 1)) := by
          gcongr; omega
        omega
    _ = ((a p).m + l + 1) * Z p + 3 * (a p).SA := by ring
    _ ≤ _ := by gcongr; exact le_self_add

end Sizes

/-! ## Valuations by laws -/

variable {S : Interface} {α β : Type} [Enc α] [Enc β] {x : α} {L : Laws S} {p p' : S.Query → ℝ≥0∞} {t : Alg S β}
  {ans : AllowedAnswers S} {ρ z N : ℕ} {V : FnT (effSig Θ) Unit}

omit [Enc β] in
theorem wp_price_le {y y' : ℝ≥0∞} (le : y ≤ y') (hp : ∀ q, 1 + p q ≤ p' q) :
    t.wp ((L.fn (y • p)).toT.price y') y' 0 () ≤ y' * t.wp (L.fn p') 1 0 := by
  refine (wp_toT ((L.fn (y • p)).price y') 0).trans_le (wp_le_mul (L.good _) (mul_one y').ge fun q _ f => ?_)
  rw [Fn.price, Laws.fn, Laws.fn, ← add_assoc]
  refine add_le_add_left (le_trans ?_ (mul_le_mul_right (hp q) y')) _
  rw [mul_add, mul_one]; exact add_le_add_right (mul_le_mul_left le _) _

/-- The runs are worth what the algorithm is worth under the laws `L`. -/
@[expose] def Valued (P : Prog Ω Empty) (M : ℕ) (V : FnT (effSig Θ) Unit) (x : α) (L : Laws S) (p : S.Query → ℝ≥0∞)
    (t : Alg S β) (ρ z : ℕ) : Prop :=
  ∀ τ (f : β → Unit → ℝ≥0∞), Priced P [(wordsOf x).length] (wordsOf x) M V τ (fun l μ => said (f · μ) l) ()
  (z * τ * (bitSize x + 1) + t.wp ((L.fn ((τ * ρ) • p)).toT.price (z * τ)) (z * τ) f ())

namespace Valued

variable (h : Valued P M V x L p t ρ z)
include h

theorem time (supp : ∀ q, ∀ μ ∈ L q, ∀ a, μ a ≠ 0 → ans q a) (le : ρ ≤ z) (hp : ∀ q, 1 + p q ≤ p' q)
    (hN : t.wp (L.fn p') 1 0 ≤ N) :
    Priced P [(wordsOf x).length] (wordsOf x) M V 1 (fun l _ => said (gate (t.Out ans)) l) ()
    (z * (N + bitSize x + 1) : ℕ) := by
  refine (h 1 fun y _ => gate (t.Out ans) y).mono
    ((add_le_add_right ((wp_mono_apply ((Laws.good_of supp _).toT.price _) (g := 0)
    (fun b o _ => iInf_le _ o) ()).trans ((wp_price_le (by simpa using le) hp).trans (mul_le_mul_right hN _)))
      _).trans_eq ?_)
  push_cast; ring

open Classical in
theorem prob {L' : Laws S} (sub : ∀ q, L q ⊆ L' q) (good : β → Prop) :
    Priced P [(wordsOf x).length] (wordsOf x) M V 0 (fun l _ => said (fun y => if good y then 1 else 0) l) ()
    (t.prob L' good) := by
  refine (h 0 fun y _ => if good y then 1 else 0).mono (le_trans (le_of_eq ?_) (prob_mono_laws sub))
  simp only [mul_zero, zero_mul, zero_add, zero_smul]
  exact (wp_toT ((L.fn 0).price 0) _).trans (by rw [Fn.price_zero]; rfl)

end Valued

end QL.Tape

namespace QL

open QL.BinaryTree Alg Tape Crypto
open Machine (Rec good_deaf)

variable {ι : Type} {sz : ι → ℕ} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {x : ∀ i, α i} {M : ι → ℕ∞}
  {S : ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] {ans : ∀ i, AllowedAnswers (S i)}
  {t : ∀ i, Alg (S i) (β i)} {G : ι → Type} {rans : ∀ i, AllowedAnswers (rawSig (G i))}
  {h : ∀ i q, Alg (rawSig (G i)) ((S i).Answer q)} {a : ι → ℕ} (ht : Big (bare sz) (fun i => [enc (x i)]) M ans t)
  (ha : PBd (bare sz) a) (hh : Server (bare sz) (fun i => (t i).Asked (ans i)) rans h)
  (sure : ∀ i q, (t i).Asked (ans i) q → (h i q).Sure (rans i) (ans i q))
include ht ha hh sure

/-- One program; `z` steps for an event, `ρ` for a round; the stacks are bounded through `R`. The calls to the outside
`X` take at most `N` steps; one of kind `true` is charged `g` rounds, if these pay for a constant times its steps. -/
theorem Big.exists_voiced : ∃ᵈ (s : Source) (c : ℕ × ℕ), ∀ i (Ω : Type) (ar : Arity Ω Empty) (X : Outside (Rec ar))
      (xc : Ext (Adjoin Ω)) (SA : ℕ), Tape.Lends xc X SA → Looks recordC X.keep → ∀ R N : ℕ,
      (∀ b q n, X.ok b q n → X.time b q n ≤ N) →
      ∃ ρ z room rate : ℕ, 1 ≤ ρ ∧ ρ ≤ z ∧ bodyConst s.width s.code + 10 ≤ z ∧ 6 * z ≤ Machine.roundsAt c (sz i) ∧
        z + room ≤ (R + bitSize (x i) + (R + N + bitSize (x i)).log2 + 1) * Machine.roundsAt c (sz i) + 3 * SA ∧
        (5000 ≤ rate ∧ ρ ≤ rate * (20 * (s.width + 1))) ∧
        ∀ g, (∀ q n, X.ok true q n → 5000 * X.time true q n ≤ rate * g q n) →
        ∀ (ω : Type) (_ : Marking (ω → ℝ≥0∞)) (V : FnT (effSig (Rec ar)) ω) τ E (f : β i → ω → ℝ≥0∞) μ, V.Good ⊤ →
          Keeps X V → M i ≤ R ∨ WithinKept (X.stretch 0) V (ans i) (t i) (h i) (rans i) (a i) μ R →
          Worth (X.rated g) V (τ * ρ) (ans i) (t i) (h i) (rans i) (a i) E →
          Goes V τ (shownBy fun l μ => said (f · μ) l) room 0 (s.voiced xc)
            (.start [(wordsOf (x i)).length] (wordsOf (x i))) μ
            (z * τ * (bitSize (x i) + 1) + (t i).wp (E.price (z * τ)) (z * τ) f μ) := by
  obtain ⟨c, w, cap, J, hcap, hJ, bounded⟩ := ht.exists_rounds ha hh sure
  let Γ := bare fun p : ι × ℕ × ℕ × ℕ => sz p.1
  let sizes (p : Γ.ι) : Sizes := ⟨w, J p.1, roundCost w c (cap p.1), guestSpace w c (cap p.1), bodyConst w c + 10,
    wordsOf (x p.1), p.2.1 + bitSize (x p.1), p.2.2.1, p.2.2.2⟩
  have lift {n} (h : PBd (bare sz) n) : PBd Γ fun p => n p.1 := h.via (Γ := Γ) (·.1) .sz
  have short p : (sizes p).input.length ≤ (sizes p).m := by simp only [sizes, length_wordsOf_eq]; omega
  obtain ⟨q, hq, bound⟩ := Sizes.exists_bound (a := sizes) (fun _ => rfl) (lift hJ)
    ((lift hcap).roundCost w c) ((lift hcap).guestSpace w c) (.const _) short
  obtain ⟨k, soft⟩ := hq.exists_roundsAt
  refine ⟨⟨c, w⟩, k, fun i Ω ar X xc SA hx hr R N hN => ?_⟩
  let s := sizes (i, R, N, SA)
  obtain ⟨time, space⟩ := bound (i, R, N, SA)
  obtain ⟨large, dear, cheap⟩ := s.round_le
  refine ⟨s.round, s.event, s.T + s.dims.room, s.rate, by omega, le_add_left le_self_add,
    le_add_left le_add_self, time.trans (soft _),
    Nat.add_right_comm R N _ ▸ space.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (soft (i, R, N, SA))) _),
    ⟨large, cheap⟩, fun g paid ω m V τ E f μ hV keeps mem W => ?_⟩
  have serves : Serves xc recordC V τ ((X.rated g).worth V (τ * s.round)) SA 0 N :=
    hx.serves hr hV hN fun b q n ok => by
      rw [mul_assoc, ← Nat.cast_mul]
      refine mul_le_mul_right (Nat.cast_le.2 ?_) τ
      cases b
      · exact Nat.mul_le_mul_right _ (by omega)
      · have := paid q n ok
        exact le_trans (by omega) ((mul_assoc 10 s.rate _).ge.trans (Nat.mul_le_mul_right (g q n) dear))
  have high : J i * (R + (enc (x i)).prefixCode.length + 1) + 1 ≤ s.Y := by
    simp only [s, sizes, Sizes.Y, bitSize_eq, Nat.add_mul]; omega
  have value := bounded i R (s.Y + 0) (le_add_right (Nat.cast_le.2 high)) ω m _ _ E f (fun l μ => said (f · μ) l) μ
    serves.good (fun v => keeps v) (mem.imp_right (WithinKept.lasts (X := X.stretch 0))) W
    fun b μ => said_le (f := (f · μ)) (by rw [bitsOf_eq])
  rw [← bitSize_eq, ← wordsOf_eq] at value
  have event : J i * (τ * s.round) ≤ s.event * τ := by
    rw [mul_comm τ, ← mul_assoc]
    exact mul_le_mul_left (mod_cast le_self_add) _
  rw [← Prog.Store.start_append_zero]
  exact goes_hostProgram (s.suits (short _)) serves hV large s.le_rounds (.of_check rfl)
    (show s.U + 20 ≤ _ from le_trans (by unfold Sizes.rate; omega) dear) (Dims.roomy_zero (add_zero _).le)
    (Nat.cast_add ..).ge rfl fun n =>
      (value n).trans (add_le_add (mul_le_mul_left event _) (wp_price_mono_apply W.good event μ))

/-- The case of an outside that does not call the recorder and whose steps are charged as rounds. -/
theorem Big.exists_loud :
    ∃ᵈ (s : Source) (c : ℕ × ℕ), ∀ i (Ω : Type) (ar : Arity Ω Empty) (X : Outside ar.qsig) (xc : Ext Ω)
      (SA : ℕ), Tape.Lends xc X SA → ∀ R N : ℕ, (∀ b q n, X.ok b q n → X.time b q n ≤ N) →
      ∃ ρ z room : ℕ, 1 ≤ ρ ∧ ρ ≤ z ∧ bodyConst s.width s.code + 10 ≤ z ∧ 6 * z ≤ Machine.roundsAt c (sz i) ∧
        z + room ≤ (R + bitSize (x i) + (R + N + bitSize (x i)).log2 + 1) * Machine.roundsAt c (sz i) + 3 * SA ∧
        ∀ (ω : Type) (_ : Marking (ω → ℝ≥0∞)) (V : FnT (effSig (Rec ar)) ω) τ E (f : β i → ω → ℝ≥0∞) μ, V.Good ⊤ →
          Keeps X.loud V → M i ≤ R ∨ WithinKept (X.stretch 0).loud V (ans i) (t i) (h i) (rans i) (a i) μ R →
          Worth X.loud V (τ * ρ) (ans i) (t i) (h i) (rans i) (a i) E →
          Goes V τ (shownBy fun l μ => said (f · μ) l) room 0 (s.loud xc)
            (.start [(wordsOf (x i)).length] (wordsOf (x i))) μ
            (z * τ * (bitSize (x i) + 1) + (t i).wp (E.price (z * τ)) (z * τ) f μ) := by
  obtain ⟨s, c, ready⟩ := ht.exists_voiced ha hh sure
  refine ⟨s, c, fun i Ω ar X xc SA hx R N hN => ?_⟩
  obtain ⟨ρ, z, room, rate, one, round, short, event, space, ⟨large, -⟩, priced⟩ :=
    ready i Ω ar X.loud _ SA hx.loud looks_recordC R N hN
  have full := priced (X.loud.time true) fun q n _ => Nat.mul_le_mul_right _ large
  rw [Outside.rated_self] at full
  exact ⟨ρ, z, room, one, round, short, event, space, full⟩

end QL
