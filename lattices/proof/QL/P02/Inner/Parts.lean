/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Inner.Coins
import QL.P02.Tower.End
import QL.Text.Alg.Law.Chance
import QL.P02.CoinsTime.Sis
import QL.P02.PartOne.End
public import QL.Text.Alg.Law.Coupled
import QL.Close.Party.Next
public import PaperDetails.Common.Alg.Logged

/-! # Paper 2, Proposition A.4: a procedure is cut at its uniform choices

A part replays the choices and answers so far, which are its state, and runs up to the next choice. -/

public section

namespace QL.P02

open Common Alg Draw
open scoped ENNReal

variable {n m : ℕ} {I V : Type}

/-- The uniform choices and the queries of a procedure, up to its output. -/
private inductive Plan (I V : Type) (m : ℕ) : Type
  | ret (ζ : Option (Fin m → ℤ))
  | pick (a : ℕ) (k : ℕ → Plan I V m)
  | ask (x : I) (k : Option V → Plan I V m)

namespace Plan

/-- The counterpart of `Alg.wp`. -/
private def wp (E : Fn (Ideal n I fun _ => V)) (f : Option (Fin m → ℤ) → ℝ≥0∞) : Plan I V m → ℝ≥0∞
  | ret ζ => f ζ
  | pick a k => E (.inl (.inl a)) fun j => (k j).wp E f
  | ask x k => E (.inr x) fun o => (k o).wp E f

/-- A text without Gaussian draws, followed by the plans `κ`, is a plan. -/
private theorem exists_wp {ans : AllowedAnswers (Ideal n I fun _ => V)} {α : Type}
    {t : Alg (Ideal n I fun _ => V) α} {u} (h : t.Unfolds ans u) (asks : t.Asks ans UnifOnly) (κ : α → Plan I V m) :
    ∃ π : Plan I V m, ∀ E : Fn _, E.Good ans → ∀ f, π.wp E f = t.wp E 0 fun a => (κ a).wp E f := by
  induction h with
  | pure a => exact ⟨κ a, fun _ _ _ => rfl⟩
  | note => exact ⟨κ (), fun _ _ _ => rfl⟩
  | ask q =>
    rcases q with (a | _) | x
    exacts [⟨pick a κ, fun _ _ _ => rfl⟩, (asks _ rfl).elim, ⟨ask x κ, fun _ _ _ => rfl⟩]
  | @bind _ _ t k _ _ _ _ first rest =>
    classical
    choose κ' same using fun a (o : t.Out ans a) => rest a o (fun q asked => asks q (.inr ⟨a, o, asked⟩)) κ
    obtain ⟨π, hπ⟩ := first (fun q asked => asks q (.inl asked)) fun a => if o : t.Out ans a then κ' a o else ret none
    refine ⟨π, fun E hE f => (hπ E hE f).trans ?_⟩
    rw [wp_bind]
    refine le_antisymm (wp_mono hE fun a o => ?_) (wp_mono hE fun a o => ?_) <;> simp [o, same a o E hE]
  | loop _ round =>
    obtain ⟨π, hπ⟩ := round (fun q asked => asks q (asked_round.1 asked)) κ
    exact ⟨π, fun E hE f => (hπ E hE f).trans ((wp_round hE).trans (zero_add _)).symm⟩

variable [Enc V]

/-- At most `D` choices and queries, as long as the answers have size at most `b`; the ranges of the choices and the
output have size at most `w`. -/
private inductive Fits (b w : ℕ) : Plan I V m → ℕ → Prop
  | ret {ζ D} : leafCount ζ ≤ w → Fits b w (ret ζ) D
  | pick {a k D} : 1 ≤ a → leafCount a ≤ w → (∀ j < a, Fits b w (k j) D) → Fits b w (pick a k) (D + 1)
  | ask {x k D} : (∀ o : Option V, (∀ y ∈ o, leafCount y ≤ b) → Fits b w (k o) D) → Fits b w (ask x k) (D + 1)

/-- A choice of the form in `Fits` or a query. -/
private def Short (w : ℕ) : (Ideal n I fun _ => V).Query → Prop :=
  Sum.elim (Sum.elim (fun a => 1 ≤ a ∧ leafCount a ≤ w) ⊥) ⊤

open Classical in
private theorem fits_of_wp_le {b w D : ℕ} {π : Plan I V m}
    (h : π.wp ((Laws.on (idealAns n fun _ => b)).fn fun q => if Short w q then 1 else ⊤)
      (fun ζ => if leafCount ζ ≤ w then 0 else ⊤) ≤ D) : π.Fits b w D := by
  have rest {D : ℕ} {x : ℝ≥0∞} {P : Prop} (h : (if P then 1 else ⊤) + x ≤ D) : P ∧ ∃ D' : ℕ, D = D' + 1 ∧ x ≤ D' := by
    have holds : P := by_contra fun no => by simp [no] at h
    rw [ite_eq_left holds] at h
    obtain _ | D := D
    · simp at h
    · exact ⟨holds, D, rfl, by rwa [Nat.cast_succ, add_comm, ENNReal.add_le_add_iff_right ENNReal.one_ne_top] at h⟩
  let S := Ideal n I fun _ => V
  induction π generalizing D with
  | ret ζ => exact .ret (by_contra fun long => by simp [wp, long] at h)
  | pick a k ih =>
    obtain ⟨⟨pos, short⟩, D, rfl, -⟩ := rest ((Laws.le_fn_on (S := S) (q := .inl (.inl a)) (a := (0 : ℕ)) id).trans h)
    refine .pick pos short fun j lt => ih j ?_
    obtain ⟨-, _, ⟨⟩, le⟩ := rest ((Laws.le_fn_on (S := S) (q := .inl (.inl a)) (a := j) fun _ => lt).trans h)
    exact le
  | ask x k ih =>
    obtain ⟨-, D, rfl, -⟩ := rest ((Laws.le_fn_on (S := S) (q := .inr x) (a := none) nofun).trans h)
    refine .ask fun o short => ih o ?_
    obtain ⟨-, _, ⟨⟩, le⟩ := rest ((Laws.le_fn_on (S := S) (q := .inr x) (a := o) short).trans h)
    exact le

/-! ## The parts of a plan -/

/-- What remains after a choice or an answer. -/
private def after : Plan I V m → ℕ ⊕ Option V → Plan I V m
  | pick _ k, .inl j => k j
  | ask _ k, .inr o => k o
  | π, _ => π

/-- The run up to the next choice, after the choices and answers `H`. -/
private def upTo : Plan I V m → List (ℕ ⊕ Option V) → Alg (askSig I fun _ => V) (Move m)
  | ret ζ, _ => .pure (.inl ζ)
  | pick a _, H => .pure (.inr (a - 1, bitsOf H))
  | ask x k, H => (Alg.ask (S := askSig I fun _ => V) x).bind fun o => (k o).upTo (H ++ [.inr o])

/-- The law of the output of `upTo`. -/
private noncomputable def upToLaw (𝒪 : RandomFunction I fun _ => V) : Plan I V m → List (ℕ ⊕ Option V) → PMF (Move m)
  | ret ζ, _ => .pure (.inl ζ)
  | pick a _, H => .pure (.inr (a - 1, bitsOf H))
  | ask x k, H => (𝒪 x).bind fun o => (k o).upToLaw 𝒪 (H ++ [.inr o])

private theorem dist_upTo (𝒪 : RandomFunction I fun _ => V) (π : Plan I V m) (H) :
    (π.upTo H).Dist (.one (S := askSig I fun _ => V) 𝒪) (π.upToLaw 𝒪 H) := by
  induction π generalizing H with
  | ret | pick => exact .pure _
  | ask x k ih => exact .bind (.ask rfl) fun o _ => ih o _

/-- The choices and answers before a part: those in its state, and the number that was drawn last. -/
private noncomputable def before (s : List Bool × ℕ) : List (ℕ ⊕ Option V) :=
  Function.extend bitsOf (· ++ [.inl s.2]) (fun _ => []) s.1

private theorem before_start : before ([], 0) = ([] : List (ℕ ⊕ Option V)) := by
  refine Function.extend_apply' _ _ _ fun ⟨H, e⟩ => ?_
  have length := leafCount_le_length_bitsOf H
  have pos := length_lt_leafCount H
  simp only [e, List.length_nil] at length
  omega

private theorem before_bitsOf [Enc.Injective V] (H : List (ℕ ⊕ Option V)) (j : ℕ) :
    before (bitsOf H, j) = H ++ [.inl j] :=
  bitsOf_injective.extend_apply ..

end Plan

section
variable [Enc V] {q : Fin m → ℕ} {𝒪 : RandomFunction I fun _ => V} {b w l : ℕ} {a : Input n q}
  {f : Option (Fin m → ℤ) → ℝ≥0∞}

/-- The oracle that gives the parts of the plans. -/
private noncomputable def partLaw (π : Input n q → Plan I V m) (𝒪 : RandomFunction I fun _ => V) (x : Stage n q) :
    PMF (Move m) :=
  ((Plan.before x.2).foldl Plan.after (π x.1)).upToLaw 𝒪 (Plan.before x.2)

/-- The expectation of `f` when the rounds `L` of `givenText` remain and the state is `s`. -/
private noncomputable def rounds (𝒪' : RandomFunction (Stage n q) fun _ => Move m) (a : Input n q)
    (f : Option (Fin m → ℤ) → ℝ≥0∞) (L : List ℕ) (s : List Bool × ℕ) : ℝ≥0∞ :=
  (forEachUntil L s fun _ => nextPart a).wp ((idealLaws n 𝒪').fn 0) 0 fun r => f (r.getRight?.bind id)

/-- The same when a part has ended with `o`. -/
private noncomputable def moved (𝒪' : RandomFunction (Stage n q) fun _ => Move m) (a : Input n q)
    (f : Option (Fin m → ℤ) → ℝ≥0∞) (L : List ℕ) (o : Option (Move m)) : ℝ≥0∞ :=
  (o.getD (.inl none)).elim f fun x => ∑' j, uniformBelow (x.1 + 1) j * rounds 𝒪' a f L (x.2, j)

private theorem rounds_cons {𝒪' : RandomFunction (Stage n q) fun _ => Move m} {y L s} :
    rounds 𝒪' a f (y :: L) s = ∑' o, 𝒪' (a, s) o * moved 𝒪' a f L o := by
  rw [rounds, wp_forEachUntil_cons (Laws.good ..), zero_add, nextPart, wp_bind, dist_consult]
  refine tsum_congr fun o => congrArg _ ?_
  rw [moved]
  cases o.getD (.inl none)
  exacts [rfl, dist_pick _ _]

private theorem idealAns_of_laws :
    ∀ x, idealLaws n (𝒪.clip fun _ => b) x ⊆ Laws.on (idealAns n fun _ => b) x := by
  rintro ((c | _) | x) _ rfl y hy
  · exact fun pos => (mem_support_uniformBelow pos).1 hy
  · obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact fun _ => add_sub_cancel_left (G := QVec n) .. ▸ vecMul_mem_spanZ _ z
  · exact idealAns_of_orcAns (.inr x) y hy

/-- The parts, with the choices between them, run the plan `ρ` that remains after `H`. -/
private theorem tsum_upToLaw [Enc.Injective V] {π : Input n q → Plan I V m} {N : ℕ} (hb : b ≤ w)
    (hl : 4 * N + 2 * w + 3 ≤ l) {ρ : Plan I V m} {D : ℕ} (fits : ρ.Fits b w D) {H : List (ℕ ⊕ Option V)} {L : List ℕ}
    (here : H.foldl Plan.after (π a) = ρ) (size : leafCount H + D * (2 * w + 4) ≤ N) (left : D ≤ L.length) :
    ∑' y, ρ.upToLaw (𝒪.clip fun _ => b) H y *
      moved (RandomFunction.clip (O := fun _ => Move m) (fun _ => l) fun x =>
        (partLaw π (𝒪.clip fun _ => b) x).map some) a f L
        (clip l (some y)) =
      ρ.wp ((idealLaws n (𝒪.clip fun _ => b)).fn 0) f := by
  induction fits generalizing H L with
  | @ret ζ _ short =>
    have read : clip l (some (.inl ζ : Move m)) = some (.inl ζ) :=
      clip_eq_some.2 ⟨rfl, show 1 + leafCount ζ ≤ l by omega⟩
    rw [Plan.upToLaw, PMF.tsum_pure_mul, read]
    rfl
  | @pick c k D pos short _ ih =>
    have range := leafCount_nat_mono (c.sub_le 1)
    have state := (leafCount_bits_le (bitsOf H)).trans
      (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (length_bitsOf_le H)))
    have read : clip l (some (.inr (c - 1, bitsOf H) : Move m)) = some (.inr (c - 1, bitsOf H)) :=
      clip_eq_some.2 ⟨rfl, show 2 + (leafCount (c - 1) + leafCount (bitsOf H)) ≤ l by omega⟩
    obtain _ | ⟨y, L⟩ := L
    · simp at left
    rw [Plan.upToLaw, PMF.tsum_pure_mul, read]
    simp only [moved, Option.getD_some, Sum.elim_inr, Nat.sub_add_cancel pos]
    refine (PMF.tsum_mul_congr fun j hj => ?_).trans (dist_pick (n := n) (𝒪 := 𝒪.clip fun _ => b) c _).symm
    have lt : j < c := (mem_support_uniformBelow pos).1 hj
    have number := leafCount_nat_mono lt.le
    have entry : leafCount [(.inl j : ℕ ⊕ Option V)] = 1 + leafCount j + 1 := rfl
    have longer := leafCount_append H [.inl j]
    rw [rounds_cons, ← ih j lt (H := H ++ [.inl j]) (by simp [here, Plan.after]) (by rw [add_mul] at size; omega)
      (by simpa using left), RandomFunction.clip, PMF.map_comp, PMF.tsum_map_mul, partLaw, Plan.before_bitsOf]
    simp [here, Plan.after]
  | @ask x k D _ ih =>
    rw [Plan.upToLaw, PMF.tsum_bind_mul]
    refine (PMF.tsum_mul_congr fun o ho => ?_).trans (dist_consult (n := n) (𝒪 := 𝒪.clip fun _ => b) x _).symm
    have short : ∀ y ∈ o, leafCount y ≤ b := idealAns_of_orcAns (n := n) (𝒪 := 𝒪) (bd := fun _ => b) (.inr x) o ho
    have entry : leafCount [(.inr o : ℕ ⊕ Option V)] ≤ b + 5 := by
      rcases o with _ | y
      · exact Nat.le_add_left ..
      · exact show 2 + (2 + leafCount y) + 1 ≤ _ by have := short y rfl; omega
    have longer := leafCount_append H [.inr o]
    exact ih o short (by simp [here, Plan.after]) (by rw [add_mul] at size; omega) (by omega)

/-- A procedure with at most `D` steps, whose choices, answers and outputs have size at most `w`, is cut at its uniform
choices: the parts are texts that only query the oracle. -/
theorem CombSteps.exists_parts [Enc.Injective V] {D : ℕ}
    {t : Input n q → Alg (Ideal n I fun _ => V) (Option (Fin m → ℤ))} (h : CombSteps (fun _ => b) D t) (hb : b ≤ w)
    (ranges : ∀ a (c : ℕ), (t a).Asked (idealAns n fun _ => b) (.inl (.inl c)) → leafCount c ≤ w)
    (outputs : ∀ a, (t a).Sure (idealAns n fun _ => b) (leafCount · ≤ w)) (hl : 4 * D * (2 * w + 4) + 2 * w + 7 ≤ l) :
    ∃ part : Stage n q → Alg (askSig I fun _ => V) (Move m), ∀ 𝒪 : RandomFunction I fun _ => V,
      ∃ law : Stage n q → PMF (Move m),
      (∀ x, (part x).Dist (.one (S := askSig I fun _ => V) (𝒪.clip fun _ => b)) (law x)) ∧
      ∀ a μ, (t a).Dist (idealLaws n (𝒪.clip fun _ => b)) μ →
        (givenText l a).Dist (idealLaws n (RandomFunction.clip (fun _ => l) fun x => (law x).map some)) μ := by
  have total : ∀ x, ∃ o, idealAns n (I := I) (O := fun _ => V) (fun _ => b) x o := by
    rintro ((c | x) | x)
    exacts [⟨(0 : ℕ), id⟩, ⟨x.2.2, fun _ => (sub_self x.2.2).symm ▸ zero_mem _⟩, ⟨none, nofun⟩]
  choose u unfolds using fun a => exists_unfolds total (ne_top_of_le_ne_top (ENNReal.natCast_ne_top D) (h.events a))
  choose π same using fun a => Plan.exists_wp (unfolds a) (h.asks a) .ret
  have fits (a) : (π a).Fits b w D := by
    refine Plan.fits_of_wp_le ((same a _ (good_on ..) _).trans_le (le_trans ?_ (h.events a)))
    refine (wp_mono (good_on ..) fun ζ o => (ite_eq_left (outputs a ζ o)).le).trans
      (wp_mono_fn (good_on ..) zero_le fun x asked _ => Laws.fn_mono (fun _ => id) (ite_eq_left ?_).le)
    rcases x with (c | _) | _
    exacts [⟨h.asks a _ asked, ranges a c asked⟩, h.asks a _ asked, trivial]
  refine ⟨fun x => ((Plan.before x.2).foldl Plan.after (π x.1)).upTo (Plan.before x.2), fun 𝒪 =>
    ⟨partLaw π _, fun x => Plan.dist_upTo _ _ _, fun a μ dist f => ?_⟩⟩
  obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  have whole :=
    tsum_upToLaw (𝒪 := 𝒪) (f := f) (N := 1 + D * (2 * w + 4)) (l := l + 1) hb (by rw [mul_assoc] at hl; omega)
    (fits a) (H := []) (L := (List.range l).map .succ) rfl le_rfl (by simp; nlinarith)
  rw [← dist, ← show _ = (t a).wp _ 0 f from same a _ (Laws.good_of idealAns_of_laws 0) f, ← whole, givenText, wp_bind,
    List.range_succ_eq_map]
  refine rounds_cons.trans ?_
  same_draws [RandomFunction.clip, PMF.tsum_map_mul, partLaw, Plan.before_start]

end

/-! ## Algorithm 11.8 -/

/-- The text of Algorithm 11.8 is run in polynomial time, for every input. -/
private theorem Tw.Given.text {Γ : Ctx} {n m q : Γ.ι → ℕ} [∀ i, NeZero (m i)] [∀ i, NeZero (q i)]
    {T : ∀ i, Tw (n i) (m i) (q i)} (h : Tw.Given Γ T) : Brisk (Γ.all fun i => Input (n i) (T i).modulus)
      (fun x => idealAns (n x.1) fun _ => sisBd (m x.1) (T x.1).bsq) fun x => (T x.1).text (Tw.units (q x.1)) x.2.1 :=
  have table := h.read (h.table h.ϱ₀)
  Tw.Kept.text ⟨table, table.poly_modulus, table.poly_width, table.poly_rs, table.poly_steps, by poly [Tw.units]⟩
    (bd_sisBd h.m h.bsq)

/-- One polynomial bound for the steps, the ranges of the choices, the answers and the output of Algorithm 11.8. -/
private theorem Tw.Given.exists_bound {Γ : Ctx} {n m q : Γ.ι → ℕ} [∀ i, NeZero (m i)] [∀ i, NeZero (q i)]
    {T : ∀ i, Tw (n i) (m i) (q i)} (h : Tw.Given Γ T) : ∃ w, PBd Γ w ∧ ∀ i, sisBd (m i) (T i).bsq ≤ w i ∧ ∀ a,
      let ans := idealAns (n i) fun _ => sisBd (m i) (T i).bsq
      let t := (T i).text (Tw.units (q i)) a
      t.events (.on ans) ≤ w i ∧ t.Sure ans (leafCount · ≤ w i) ∧
        ∀ c : ℕ, t.Asked ans (.inl (.inl c)) → leafCount c ≤ w i := by
  have table := h.read (h.table h.ϱ₀)
  have answers := bd_sisBd h.m h.bsq
  have moduli : Poly (Γ.all fun i => Fin (T i).mb) fun p => (T p.1).modulus p.2.1 := by poly [table.poly_modulus]
  have inputs : Small Γ (fun i => Input (n i) (T i).modulus) fun _ _ => True :=
    (Small.lam (P := fun i _ v => ∀ _ : Fin (n i), True) (.fin table.mb)
      (.pi (.fin h.n.weaken) (.zmod moduli))).mono fun _ _ _ _ _ => trivial
  obtain ⟨E, hE, events⟩ := h.text.events
  obtain ⟨_, K, hK, sizes⟩ := h.text.exists_bound
  obtain ⟨w, hw, le⟩ := (hE.add hK).of_ext inputs
  refine ⟨_, answers.add hw, fun i => ⟨le_self_add, fun a => ?_⟩⟩
  have both : E ⟨i, a, trivial⟩ + K ⟨i, a, trivial⟩ ≤ w i := le i a trivial
  obtain ⟨-, outputs, queries⟩ := sizes ⟨i, a, trivial⟩
  refine ⟨(events ⟨i, a, trivial⟩).trans (Nat.cast_le.2 (by omega)), fun ζ o => (outputs ζ o).trans (by omega),
    fun c asked => ?_⟩
  have query : 1 + (1 + leafCount c) ≤ _ := queries _ asked
  omega

/-- PAPER. P02 Lemma 11.9: the text of Algorithm 11.8, with exact draws, is a combining procedure. Its transcript `τ`,
an element of a countable set, consists of all random choices, the queries and the answers, and determines the output
`res τ`. -/
theorem towerCombines {n m q : ℕ} [NeZero m] [NeZero q] (T : Tw n m q) (𝒪 : SisOrc n m q)
    (hT : T.Valid)
    (h𝒪 : T.δ ≤ 𝒪.success (SISIn n m q {z | √(∑ j, z j ^ 2 : ℤ) ≤ √T.bsq ∧ Int.gcd (Finset.univ.gcd z) q = 1})
      (uniformLaw _)) :
    Countable (History (SisIdeal n m q)) ∧
      ∃ K res per, (∀ a, IdealLaw 𝒪 ((T.text (Tw.units q) a).logged []) ((K a).map fun τ => (res τ, τ))) ∧
        IsCombining T.width √T.hsq (q * T.ϱ₀) T.rs (9 / 10) K res per :=
  have ⟨K, res, per, logs, combining⟩ := Tw.isCombining hT h𝒪
  ⟨inferInstance, K, res, per, fun a => idealLaw_iff.2 (logs a), combining⟩

open End in
/-- PAPER. P02 Algorithm 11.8 meets the hypothesis of P02 Proposition A.4. The time: one program `A` executes the
algorithm, with its uniform choices made from random bits for any precision `p`, and halts in polynomial time on every
run. The form `GivesCombining`: a polynomial `l` bounds the number of the parts and the sizes of their answers; the
parts make no random choice, they query the oracle for SIS, whose answers are read up to the size of solutions, and the
output keeps its law. -/
theorem towerGiven : ∃ (_ : Draw.Reals) (c : ℕ) (A : PolyOracleProgram),
    ∀ (n m q : ℕ) [NeZero m] [NeZero q] (T : Tw n m q),
    T.Valid → let l := Cryptography.polyIn c (UnaryNumber.mk T.told, T.input (UnaryNumber.mk n))
    (∀ (p : ℕ) (a : Input n T.modulus), A.Halts (T.told + p) (T.input (UnaryNumber.mk n, UnaryNumber.mk p, a)) ∧
      A.Executes (T.told + p) (T.input (UnaryNumber.mk n, UnaryNumber.mk p, a)) (fun _ => sisBd m T.bsq)
        ((T.text (Tw.units q) a).subst (withCoins p))) ∧
    ∃ part : Stage n T.modulus → Alg (askSig (SisInst n m q) fun _ => Fin m → ℤ) (Move T.mb), ∀ 𝒪 : SisOrc n m q,
      let read : SisOrc n m q := fun x => (𝒪 x).map (clip (sisBd m T.bsq))
      ∃ law : Stage n T.modulus → PMF (Move T.mb), (∀ x, (part x).Distributed (.fresh read) (law x)) ∧
        (∀ a μ, IdealLaw read (T.text (Tw.units q) a) μ →
          IdealLaw (fun x => ((law x).map some).map (clip l)) (givenText l a) μ) ∧
        (T.δ ≤ 𝒪.success (SISIn n m q {z | √(∑ j, z j ^ 2 : ℤ) ≤ √T.bsq ∧ Int.gcd (Finset.univ.gcd z) q = 1})
          (uniformLaw _) → GivesCombining T.width √T.hsq (q * T.ϱ₀) T.rs (9 / 10) l fun x => (law x).map some) := by
  let κ := Idx fun n m q bsq _ δ => TowerNumbers n m q bsq δ
  let T (k : κ) : Tw k.n k.m k.q := .ofNumbers k.bsq k.δ
  have input := Poly.given (x := fun k : κ => (UnaryNumber.mk (T k).told, (T k).input (UnaryNumber.mk k.n)))
  obtain ⟨w, hw, bound⟩ := (given_of_input input.snd.fst input.snd.snd input.fst (·.holds)).exists_bound
  obtain ⟨c, le⟩ := (show PBd _ fun k => 4 * w k * (2 * w k + 4) + 2 * w k + 7 by poly).exists_polyIn
  let ι := Σ k : κ, ℕ × Input k.n (T k).modulus
  obtain ⟨told, x⟩ := poly_told (u := fun i : ι => (T i.1).told + i.2.1)
    (x := fun i => (T i.1).input (UnaryNumber.mk i.1.n, UnaryNumber.mk i.2.1, i.2.2))
  have given := given_of_input x.fst x.snd.fst (told.un_sub x.snd.snd.fst |>.congr fun _ =>
    congrArg UnaryNumber.mk (Nat.add_sub_cancel ..)) (·.1.holds)
  obtain ⟨s, carries⟩ := (Fast.of_brisk (timed_withCoins given.n x.snd.snd.fst
    (brisk_coinAns (given.text.le (Ctx.Le.refl.cut x.snd.snd.snd fun _ => trivial)))
    (fun i => ((Tw.combSteps (Tw.valid_ofNumbers i.1.holds)).asks _).mono
      fun | .inl (.inl _), uniform => uniform | .inr _, _ => trivial)
    (bd_sisBd given.m given.bsq).weaken) (readable_sis given.m given.bsq)).exists_oalg
  refine ⟨inferInstance, c, s.oalg, fun n m q _ _ T valid => ?_⟩
  obtain ⟨bsq, δ, rfl⟩ : ∃ bsq δ, T = .ofNumbers bsq δ := ⟨_, _, valid.eq_ofNumbers⟩
  set T : Tw n m q := .ofNumbers bsq δ
  intro l
  let k : κ := ⟨n, m, q, bsq, 0, δ, valid.toTowerNumbers⟩
  obtain ⟨answers, runs⟩ := bound k
  have steps : CombSteps (fun _ => sisBd m T.bsq) (w k) (T.text (Tw.units q)) :=
    ⟨(Tw.combSteps valid).asks, fun a => (runs a).1⟩
  obtain ⟨part, parts⟩ := steps.exists_parts answers (fun a => (runs a).2.2) (fun a => (runs a).2.1) (le k)
  refine ⟨fun p a => ⟨(carries ⟨k, p, a⟩).halts, (carries ⟨k, p, a⟩).executes⟩, part, fun 𝒪 => ?_⟩
  intro read
  obtain ⟨law, dist, same⟩ := parts 𝒪
  have given a μ (h : IdealLaw read (T.text (Tw.units q) a) μ) :
      IdealLaw (fun x => ((law x).map some).map (clip l)) (givenText l a) μ :=
    idealLaw_iff.2 (same a μ (idealLaw_iff.1 h))
  refine ⟨law, fun x => (dist x).distributed, given, fun success => ?_⟩
  obtain ⟨K, res, per, text, combining⟩ := Tw.isCombining_output valid (success_clip_coprime success)
  exact ⟨_, fun a => given a _ (idealLaw_iff.2 (text a)), _, inferInstance, K, res, per, by simpa using combining, rfl⟩

end QL.P02
