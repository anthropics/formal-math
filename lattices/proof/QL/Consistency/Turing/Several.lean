/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Consistency.Turing.Oracle
import QL.Given.Turing.Oracle
import QL.Given.Interp.Until
import QL.Given.Interp.Coin
import QL.Close.Short.ToPoly
import QL.Given.Programs.Basic

/-! # Programs with a coin and several oracles are oracle Turing machines

The machine has one oracle. Its query is the string of a pair: the number of the oracle of the program, and the bits of
the query. -/

namespace QL

open Common Cryptography ProgramTable Crypto
open scoped ENNReal

variable {Ω : Type} (num : Ω → ℕ) {ar : Arity Ω Empty}

/-- The string of the query `q` to the oracle `o`. -/
@[expose] public def tagged (o : Ω) {n : ℕ} (q : BitVec n) : BitSequence := bitsOf (num o, bitList q)

/-- The exchanges with the oracles as strings. -/
@[expose] public def taggedLog (t : Transcript ar) : List (BitSequence × BitSequence) :=
  t.map fun e => (tagged num e.name e.query, bitList e.answer)

/-- One oracle on strings answers for all oracles of the program; the coin is fair. -/
@[expose] public noncomputable def StringOracle.forAll (K : StringOracle) (ar : Arity Ω Empty) :
    OracleLaw ar.withCoin :=
  .withCoin fun t o q => (K (taggedLog num t.base) (tagged num o q)).map (word _)

/-- No answer has more than `W` bits, and an answer for `o` has the number of bits that the program expects. -/
public structure StringOracle.Fits (K : StringOracle) (ar : Arity Ω Empty) (W : ℕ) : Prop where
  short : ∀ l s, ∀ a ∈ (K l s).support, a.length ≤ W
  exact : ∀ l o (q : BitVec (ar.inLen o)), ∀ a ∈ (K l (tagged num o q)).support, a.length = ar.outLen o

/-- Consistency: such oracles exist, if the numbers of the oracles differ and `W` bounds the lengths of their
answers. -/
public theorem StringOracle.exists_fits (inj : num.Injective) {W : ℕ} (wide : ∀ o, ar.outLen o ≤ W) :
    ∃ K : StringOracle, K.Fits num ar W := by
  classical
  let Asked (s : BitSequence) (o : Ω) := ∃ q : BitVec (ar.inLen o), tagged num o q = s
  refine ⟨fun _ s => .pure (if h : ∃ o, Asked s o then .replicate (ar.outLen h.choose) false else []),
    fun _ s a possible => ?_, fun _ o q a possible => ?_⟩
  all_goals obtain rfl := PMF.eq_of_mem_support_pure possible
  · split <;> simp [wide]
  · have asked : ∃ o', Asked (tagged num o q) o' := ⟨o, q, rfl⟩
    obtain ⟨_, same⟩ := asked.choose_spec
    have pair := eq_of_bitsOf_prefix (⟨[], (List.append_nil _).trans same⟩ : tagged num _ _ <+: _) List.prefix_rfl
    rw [dite_eq_left asked, List.length_replicate, inj (congrArg Prod.fst pair)]

variable (ar) in
/-- The coin is drawn, a query is put as a string. -/
noncomputable def askTagged :
    ∀ o, BitVec (ar.withCoin.inLen o) →
      Process (functionInterface BitSequence BitSequence) (BitVec (ar.withCoin.outLen o))
  | none, _ => flipBits 64
  | some o, q => (Process.query (S := functionInterface BitSequence BitSequence) (tagged num o q)).bind fun a =>
    .ret (word _ a)

theorem StringOracle.Fits.run_askTagged {K : StringOracle} {W : ℕ} (h : K.Fits num ar W) (t : Transcript ar.withCoin) :
    ∀ o q, (askTagged num ar o q).run (fun s l => (K l s).map fun a => (a, (s, a) :: l)) (taggedLog num t.base) =
      (K.forAll num ar t o q).map fun a => (a, taggedLog num (Transcript.base (⟨o, q, a⟩ :: t :)))
  | none, _ => run_flipBits ..
  | some o, q => by
    change _ = ((K _ _).map _).map _
    same_draws [askTagged, Process.run_bind, Process.run_query (S := functionInterface BitSequence BitSequence)] with a
    simp [taggedLog, Transcript.base, bitList_word_of_length (h.exact _ o q a ha)]

/-- The name `o` among `l` with `k = num o + 1`; the coin if there is none. -/
def nameIn : List Ω → ℕ → Adjoin Ω
  | [], _ => none
  | o :: l, k => if k = num o + 1 then some o else nameIn l k

theorem nameIn_zero (l : List Ω) : nameIn num l 0 = none := by induction l <;> simp_all [nameIn]

theorem nameIn_succ (inj : num.Injective) {l : List Ω} {o : Ω} (mem : o ∈ l) : nameIn num l (num o + 1) = some o := by
  induction mem with
  | head => simp [nameIn]
  | tail o' _ ih =>
    rw [nameIn, ih]
    split
    exacts [congrArg some (inj (by omega)), rfl]

theorem answered_askTagged {Γ : Ctx} {ar : Γ.ι → Arity Ω Empty} {W : Γ.ι → ℕ} (wide : PBd Γ W)
    (hin : ∀ o, PolyU Γ fun i => (ar i).inLen o) (hout : ∀ o, PolyU Γ fun i => (ar i).outLen o) (l : List Ω) :
    Answered (Θ := fun i => (ar i).withCoin.qsig) (nameIn num l) Γ (fun i _ (a : BitSequence) => a.length ≤ W i)
      fun i => askTagged num (ar i) := by
  let Δ := Γ.ext (fun _ => ℕ × Memory × ℕ) fun _ _ => True
  induction l with
  | nil => exact runs_coin
  | cons o l ih =>
    have bits := poly_bitList (hin o).weaken (poly_readBits (Γ := Δ) Poly.var.snd.fst Poly.var.snd.snd (hin o).weaken)
    let ask (p : Δ.ι) := tagged num o (readBits p.2.1.2.1.word p.2.1.2.2 ((ar p.1).inLen o))
    have query : Poly Δ ask := ((Poly.const (num o)).mk bits).bitsOf
    have short : Small Δ (fun _ => BitSequence) fun p a => a.length ≤ W p.1 :=
      (Small.bool.list wide.weaken).mono fun _ _ le => ⟨le, fun _ _ => trivial⟩
    have written : Poly (Δ.ext (fun _ => BitSequence) fun _ _ => True) fun p =>
        (words ((ar p.1.1).inLen o), toWords (word ((ar p.1.1).outLen o) p.2.1)) :=
      (hin o).toPoly.weaken.weaken.words.mk (.toWords (hout o).weaken⁺ (poly_word (hout o).weaken⁺ .var))
    have call : Cryptography.Runs Δ (fun p _ (a : BitSequence) => a.length ≤ W p.1) fun p =>
        ProgramTable.answer (Θ := (ar p.1).withCoin.qsig) (askTagged num (ar p.1)) (some o) p.2.1.2.1 p.2.1.2.2 :=
      (Cryptography.Runs.query (S := fun _ => functionInterface BitSequence BitSequence) (q := ask) query short).bind
        (fun _ _ _ => trivial) (.ret written)
        fun _ _ _ => rfl
    let reply (p : Δ.ι) o :=
      ProgramTable.answer (Θ := (ar p.1).withCoin.qsig) (askTagged num (ar p.1)) o p.2.1.2.1 p.2.1.2.2
    refine (Cryptography.Runs.ite (t := (reply · (some o))) (t' := fun p => reply p (nameIn num l p.2.1.1))
      (Poly.var.fst.eq (.const (num o + 1))) call.weakenSub ih.weakenSub).congr fun p => ?_
    rw [nameIn]
    split <;> rfl

/-- ANY classical program with a coin and finitely many oracles, if the widths, the length of the output and what it
is told and given are computed from `x i`: the runs that halt within `T` steps are runs of a machine with one oracle,
within a time polynomial in `T`, which it is not told, in `|x i|` and in these numbers. -/
public theorem exists_turing_several [Fintype Ω] [DecidableEq Ω] (inj : num.Injective) (P : Prog (Adjoin Ω) Empty)
    {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i} {ar : ι → Arity Ω Empty} {ps : ι → List ℕ}
    {input : ι → List Word} {m W : ι → ℕ} (told : FP x ps) (given : FP x input) (bits : FP x m)
    (widths : ∀ o, FP x fun i => ((ar i).inLen o, (ar i).outLen o))
    (wide : ∀ i o, (ar i).inLen o ≤ W i ∧ (ar i).outLen o ≤ W i) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q) (d : ℕ),
      ∀ i T, ∀ τ ≥ (bitSize (x i) + ((ps i).sum + W i + m i + T) + 2) ^ d, ∀ K : StringOracle, K.Fits num (ar i) (W i) →
        ∀ g : BitSequence → List (BitSequence × BitSequence) → ℝ≥0∞,
          (K.forAll num (ar i)).mean (m := m i) P (ps i) T (input i)
            (fun r => g (bitList r.out) (taggedLog num r.side.base)) ≤
          ∑' z, M.law τ (bitsOf (x i)) K z * z.1.elim 0 (g · z.2) := by
  let n (p : ι × ℕ) := (ps p.1).sum + W p.1 + m p.1 + p.2
  let Γ := (Ctx.given fun p : ι × ℕ => bitsOf (x p.1)).allow n
  have string : Poly Γ fun p => bitsOf (x p.1) := PolyT.allow Poly.given n
  have object : Γ.Le (.given x) (·.1) := Poly.le_given (string.val_parse.of_enc fun i => BinaryTree.parse_prefixCode _)
  have bound {b : ι × ℕ → ℕ} (le : ∀ p, b p ≤ n p := by intro; simp only [n]; omega) : PBd Γ b :=
    (PBd.allowed (.given fun p : ι × ℕ => bitsOf (x p.1)) n).of_le le
  have hW : PBd Γ fun p => W p.1 := bound
  have long : PolyU Γ fun p => m p.1 := .of_bd (bits.poly.le object) bound
  have hin o : PolyU Γ fun p => (ar p.1).inLen o :=
    .of_bd ((widths o).poly.fst.le object) (hW.of_le fun p => (wide p.1 o).1)
  have hout o : PolyU Γ fun p => (ar p.1).outLen o :=
    .of_bd ((widths o).poly.snd.le object) (hW.of_le fun p => (wide p.1 o).2)
  have shown : Poly (Γ.ext (fun _ => Memory) ⊤) fun q => bitList (readBits q.2.1.word (q.2.1.areg 0) (m q.1.1)) :=
    poly_bitList long.weaken (poly_readBits .var (Memory.areg.poly .var (.const 0)) long.weaken)
  have pursued : Pursues Γ (fun p _ (a : BitSequence) => a.length ≤ W p.1) fun p => ending (askTagged num (ar p.1))
      (P.tree (ar p.1).withCoin.qsig 0 0 (.start (ps p.1) (input p.1)) p.2) fun l =>
        if l.2.steps ≤ p.2 then some (bitList (l.1.result (m p.1))) else none := by
    refine pursues_ending (name := nameIn num Finset.univ.toList)
      (read := fun (p : ι × ℕ) C => bitList (readBits C.word (C.areg 0) (m p.1))) P (·.elim 0 (num · + 1)) ?_
      (told.poly.le object) bound (given.poly.le object) (hW.add (.const 64)) bound ?_
      (answered_askTagged num hW hin hout _) (fun _ _ => ⟨([] : BitSequence), zero_le⟩) shown fun p _ l _ _ value => ?_
    · rintro (_ | o)
      exacts [nameIn_zero .., nameIn_succ num inj (by simp)]
    · rintro p (_ | o)
      exacts [⟨zero_le, le_add_self⟩, (wide p.1 o).imp le_add_right le_add_right]
    · obtain ⟨timely, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 value
      exact ⟨timely, fun C store => by rw [Prog.Store.result, store.a, store.m]⟩
  obtain ⟨k, Q, finite, M, d, outlasts⟩ := pursued.exists_oracleTuring (e := 0) hW fun _ _ _ => le_add_left
  refine ⟨k, Q, finite, M, d, fun i T τ late K fits g => ?_⟩
  have serves :
      Process.Serves (S := functionInterface BitSequence BitSequence) (fun _ (a : BitSequence) => a.length ≤ W i) ⊤
      (fun s l => (K l s).map fun a => (a, (s, a) :: l)) ⊤ := fun s l _ _ r hr => by
    obtain ⟨a, possible, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨fits.short l s a possible, trivial⟩
  exact (mean_le_ending (φ := fun t => taggedLog num t.base) (fits.run_askTagged num)
    (f := fun r => g (bitList r)) fun _ _ => le_rfl).trans ((outlasts (i, T) τ late).1.mean_le serves ..)

end QL
