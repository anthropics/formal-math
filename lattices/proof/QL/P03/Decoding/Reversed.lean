/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Uniform.Template.Calls
import QL.Run.Party.Texts.Tape
import QL.Text.Alg.Value.Compute
public import QLStatement.P03.Text.One.Reversed
import QL.Run.Party.Texts.Unfold
import QL.Quantum.Built.Party.Around
import QL.Quantum.Uniform.Rules
public import QL.Quantum.Texts.Calls.Serves

/-! # An algorithm with calls as a template, part by part -/

public section

namespace QL

open Crypto Quantum

/-! ## The law -/

namespace Alg

variable {S : Interface} {α β σ : Type}

private theorem Unfolds.out_value {t : Alg noInterface α} {u} (h : t.Unfolds ⊤ u) : t.Out ⊤ u.value := by
  obtain ⟨b, o⟩ := u.exists_out (ans := AllowedAnswers.add ⊤ ⊤) (Sum.rec nofun fun _ => ⟨(), trivial⟩)
  exact h.certain.out o ▸ h.out.1 o

private theorem Law.forEach_snoc {L : Laws S} {f : β → σ → Alg S σ} {u : List β} {x s μ κ}
    (h : (Alg.forEach u s f).Dist L μ) (last : ∀ y ∈ μ.support, (f x y).Dist L (κ y)) :
    (Alg.forEach (u ++ [x]) s f).Dist L (μ.bind κ) := fun g => by
  rw [← h.bind last g, wp_bind]
  clear h
  induction u generalizing s <;> simp [wp_forEach_cons (L.good 0), wp_forEach_nil (L.good 0), *]

variable {W : Type} [Fintype W] {φ : W → ℂ} {r₀ r : ℕ} {R : ∀ q, Caller W r₀ (S.Answer q)} {K : ∀ q, PMF (S.Answer q)}
  {t : Alg S α} {C : Caller W r α}

theorem Reversed.exists_law (h : t.Reversed R C) (one : nsq φ = 1) (laws : ∀ q, (R q).HasLaw φ (K q)) :
    ∃ μ, t.Dist (.one K) μ ∧ C.HasLaw φ μ := by
  have reached {γ : Type} {t : Alg S γ} {μ} (h : t.Dist (.one K) μ) (y) (hy : y ∈ μ.support) : t.Out ⊤ y :=
    (h.out hy).mono fun _ _ _ => trivial
  induction h with
  | compute h => exact ⟨_, h.out_value.computed.dist _, .shown (.of (.pure _)) _⟩
  | ask q => exact ⟨_, .ask rfl, laws q⟩
  | bind _ _ ih ih' =>
    obtain ⟨μ, dist, law⟩ := ih
    obtain ⟨a, ha⟩ := μ.support_nonempty
    have := Nonempty.intro (ih' a (reached dist a ha)).choose
    choose! ν dist' law' using ih'
    exact ⟨_, dist.bind fun a ha => dist' a (reached dist a ha), law.bind one fun a ha => law' a (reached dist a ha)⟩
  | @forEach _ _ l s f _ _ _ len _ ih =>
    subst len
    have := Nonempty.intro (PMF.pure s)
    choose! ν dist law using ih
    let μ (i : ℕ) : PMF _ := i.rec (.pure s) fun i μ => μ.bind (ν i)
    have upTo i (hi : i ≤ l.length) : (Alg.forEach (l.take i) s f).Dist (.one K) (μ i) := by
      induction i with
      | zero => exact .forEach (κ := fun _ => .pure) nofun
      | succ i ih =>
        rw [List.take_succ_eq_append_getElem hi]
        exact (ih (Nat.le_of_succ_le hi)).forEach_snoc fun y hy =>
          dist i hi y (reached (ih (Nat.le_of_succ_le hi)) y hy)
    exact ⟨_, by simpa using upTo _ le_rfl, .iter (μ := fun i _ => μ i) (ν := fun i _ => ν i) (.of (.pure s)) one
      (fun i hi y hy => law i hi y (reached (upTo i hi.le) y hy)) fun _ _ => rfl⟩

/-- The output of the circuit has the distribution of the output of the algorithm. -/
theorem Reversed.hasLaw (h : t.Reversed R C) (one : nsq φ = 1) (laws : ∀ q, (R q).HasLaw φ (K q)) {μ}
    (dist : t.Dist (.one K) μ) : C.HasLaw φ μ :=
  have ⟨_, dist', law⟩ := h.exists_law one laws
  dist'.unique dist ▸ law

end Alg

/-! ## The template -/

/-- A uniform template carries out circuits that follow the algorithms `t j`; the circuits `R i 𝓢` answer the calls.
It has `N + 1` times polynomially many steps; the bound `c` for the calls also bounds the number of registers. -/
@[expose] def HReversed (Q : QCtx) [HMode] [Phase] [Among] (a o N c : Q.par.ι → ℕ) {S : Q.par.ι → Interface} {r₀ : ℕ}
    (R : ∀ i ⦃a o⦄ (𝓢 : Socket a o) q, Caller 𝓢.W r₀ ((S i).Answer q)) {Y : Q.all.ι → Type} [∀ j, Enc (Y j)]
    (t : ∀ j, Alg (S (Q.π j)) (Y j)) : Prop :=
  ∃ (r : Q.par.ι → ℕ) (C : ∀ j ⦃a o⦄ (𝓢 : Socket a o), Caller 𝓢.W (r (Q.π j)) (Y j)),
    (∀ j a o (𝓢 : Socket a o), (t j).Reversed (R _ 𝓢) (C j 𝓢)) ∧
    (HCalls Q a o (N · + 1) c r (fun j => (t j).Out ⊤) fun 𝓑 j => C j (𝓑.socket (a (Q.π j)) (o (Q.π j)))) ∧
      ∀ i, r i ≤ c i

namespace HReversed

variable [HMode] [Phase] [Among] {Q : QCtx} {a o N c c' n : Q.par.ι → ℕ} {S : Q.par.ι → Interface} {r₀ : ℕ}
  {R : ∀ i ⦃a o⦄ (𝓢 : Socket a o) q, Caller 𝓢.W r₀ ((S i).Answer q)} {X Y Z : Q.all.ι → Type} [∀ j, Enc (X j)]
  [∀ j, Enc (Y j)] [∀ j, Enc (Z j)] {t t' : ∀ j, Alg (S (Q.π j)) (Y j)}

theorem congr (h : HReversed Q a o N c R t) (e : ∀ j, t j = t' j) : HReversed Q a o N c R t' := funext e ▸ h

theorem ok (h : HReversed Q a o N c R t) : Q.Ok := have ⟨_, _, _, h, _⟩ := h; h.ok

theorem small (h : HReversed Q a o N c R t) : Small Q.all Y fun j => (t j).Out ⊤ :=
  have ⟨_, _, _, h, _⟩ := h; h.occ.small

/-- The context after `t`. -/
theorem next (h : HReversed Q a o N c R t) : (Q.ext Y fun j => (t j).Out ⊤).Ok := h.ok.ext h.small

theorem mono (h : HReversed Q a o N c R t) (hc : ∀ i, c i ≤ c' i) : HReversed Q a o N c' R t :=
  have ⟨r, C, follows, h, regs⟩ := h
  ⟨r, C, follows, h.mono (.const 1) (fun _ => (mul_one _).ge) hc, fun i => (regs i).trans (hc i)⟩

/-- A factor `N` that is itself polynomially bounded is dropped. -/
theorem polynomial (h : HReversed Q a o N c R t) (hN : PBd Q.par N) : HReversed Q a o (fun _ => 0) c R t :=
  have ⟨r, C, follows, h, regs⟩ := h
  ⟨r, C, follows, h.mono (hN.add (.const 1)) (fun _ => (one_mul _).ge) fun _ => le_rfl, regs⟩

theorem ask {q : ∀ j, (S (Q.π j)).Query} [∀ j, Enc ((S (Q.π j)).Answer (q j))]
    (h : HCalls Q a o N c (fun _ => r₀) ⊤ fun 𝓑 j => R _ (𝓑.socket (a (Q.π j)) (o (Q.π j))) (q j))
    (regs : ∀ i, r₀ ≤ c i) : HReversed Q a o N c R fun j => .ask (q j) :=
  ⟨fun _ => r₀, fun j _ _ 𝓢 => R _ 𝓢 (q j), fun _ _ _ _ => .ask _,
    (h.imp h.occ fun _ _ _ => trivial).mono (.const 1) (fun _ => by omega) fun _ => le_rfl, regs⟩

/-- The last input is computed from another one. -/
theorem feed {P : ∀ j, X j → Prop} {P' : ∀ j, Z j → Prop} {f : ∀ j, X j → Alg (S (Q.π j)) (Y j)}
    (h : HReversed (Q.ext X P) a o N c R fun p => f p.1 p.2.1) (ok : (Q.ext Z P').Ok)
    {x : ∀ p : (Q.ext Z P').all.ι, X p.1} (hx : Poly (Q.ext Z P').all x) (mem : ∀ p, P p.1 (x p)) :
    HReversed (Q.ext Z P') a o N c R fun p => f p.1 (x p) :=
  have ⟨r, C, follows, h, regs⟩ := h
  ⟨r, fun p => C ⟨p.1, x p, mem p⟩, fun p => follows ⟨p.1, x p, mem p⟩,
    (h.via (Q := Q.ext Z P') ok (φ := fun p => ⟨p.1, x p, mem p⟩)
      ⟨fun _ => rfl, .refl, Ctx.Le.refl.ext.cut hx mem⟩).mono (.const 2) (fun _ => by omega) fun _ => le_rfl, regs⟩

variable [∀ j, Enc.Injective (Y j)] [∀ j, Enc.Injective (Z j)]

/-- The records and the value of a part without calls come from one run. -/
theorem compute {t : ∀ j, Alg noInterface (Y j)} [∀ j, Nonempty (Y j)] (hQ : Q.Ok) (h : Brisk Q.all (fun _ => ⊤) t) :
    HReversed Q a o N (fun _ => 0) R fun j => (t j).compute := by
  have unfolds j := Alg.unfolds_unfold (fun q : Empty => q.elim) (h.events_ne_top j)
  have both := EffI.poly_records (h.unfold (ex := fun _ => true) fun _ (q : Empty) => q.elim)
    fun j => (unfolds j).certain
  have held := (HCalls.pure (a := a) (o := o) hQ both (.of_small both.small) fun _ => rfl).shown
    (v := fun _ y => enc y.1) [false] fun _ _ _ => rfl
  have value := held.map (f := fun _ => Prod.snd) (P' := fun j => (t j).compute.Out (S := S (Q.π j)) ⊤) Poly.var.snd
    (.of_small (h.small.mono fun _ _ => Alg.out_compute.1)) fun j _ e => e ▸ Alg.out_compute.2 (unfolds j).out_value
  exact ⟨fun _ => 0, _, fun j _ _ _ => .compute (unfolds j), value.mono (.const 2) (fun _ => by omega) fun _ => le_rfl,
    fun _ => le_rfl⟩

theorem step {y : ∀ j, Y j} (hQ : Q.Ok) (line : List ℕ) (h : Poly Q.all y) :
    HReversed Q a o N (fun _ => 0) R fun j => .step line (y j) :=
  have : ∀ j, Nonempty (Y j) := fun j => ⟨y j⟩
  compute hQ (.step line h)

theorem pure {y : ∀ j, Y j} (hQ : Q.Ok) (h : Poly Q.all y) : HReversed Q a o N (fun _ => 0) R fun j => .pure (y j) :=
  have : ∀ j, Nonempty (Y j) := fun j => ⟨y j⟩
  compute hQ (.pure h)

/-- A circuit for outputs that do not occur. -/
private def void {W Y : Type} {r : ℕ} : Caller W r Y := ⟨Empty, .step 0, nofun⟩

omit [∀ j, Enc.Injective (Y j)] in
theorem bind {k : ∀ j, Y j → Alg (S (Q.π j)) (Z j)} (h : HReversed Q a o N c R t)
    (hk : HReversed (Q.ext Y fun j => (t j).Out ⊤) a o N c' R fun p => k p.1 p.2.1) :
    HReversed Q a o N (fun i => c i + c' i) R fun j => (t j).bind (k j) := by
  classical
  have occ : Q.Occ Z fun j => ((t j).bind (k j)).Out ⊤ :=
    .of_small ((h.small.bind hk.small).mono fun _ _ ⟨y, o, o'⟩ => ⟨y, o, o'⟩)
  obtain ⟨r, C, follows, first, regs⟩ := h
  obtain ⟨r', D, follows', second, regs'⟩ := hk
  let L j ⦃a o⦄ (𝓢 : Socket a o) y : Caller 𝓢.W (r' (Q.π j)) (Z j) :=
    if o : (t j).Out ⊤ y then D ⟨j, y, o⟩ 𝓢 else void
  have same j a o (𝓢 : Socket a o) y (out : (t j).Out ⊤ y) : D ⟨j, y, out⟩ 𝓢 = L j 𝓢 y := by
    simp only [L, out, dite_true]
  refine ⟨fun i => r i + r' i, fun j _ _ 𝓢 => (C j 𝓢).bind (L j 𝓢), fun j _ _ 𝓢 => .bind (follows ..) fun y out => ?_,
    (first.bind (L := fun 𝓑 j => L j (𝓑.socket ..)) ((second.imp occ.weaken fun p _ out => ⟨_, p.2.2, out⟩).congr
      fun _ p => same _ _ _ _ _ p.2.2) occ).mono (.const 7) (fun _ => by omega) fun _ => le_rfl,
    fun i => Nat.add_le_add (regs i) (regs' i)⟩
  exact same j _ _ 𝓢 y out ▸ follows' ⟨j, y, out⟩ _ _ 𝓢

/-- A printed line, and what follows it, in whatever way the recorded value `z` is given. -/
theorem step_bind {y : ∀ j, Y j} {k : ∀ j, Y j → Alg (S (Q.π j)) (Z j)} {line : List ℕ}
    (hQ : Q.Ok) (h : Poly Q.all y)
    (hk : ∀ (Δ : Ctx) (φ : Δ.ι → Q.all.ι) (z : ∀ p, Y (φ p)), QCtx.Ok ⟨Q.par, Δ, fun p => Q.π (φ p)⟩ →
      Δ.Le Q.all φ → Poly Δ z → HReversed ⟨Q.par, Δ, fun p => Q.π (φ p)⟩ a o N c R fun p => k (φ p) (z p)) :
    HReversed Q a o N c R fun j => (Alg.step line (y j)).bind (k j) :=
  have first : HReversed Q a o N _ R _ := step hQ line h
  (first.bind (hk _ _ _ first.next Ctx.Le.refl.ext .var)).mono fun _ => (Nat.zero_add _).le

/-- A loop with a number of rounds that depends on the parameters only. -/
theorem forEach {l : ∀ j, List (X j)} {s : ∀ j, Y j} {f : ∀ j, X j → Y j → Alg (S (Q.π j)) (Y j)} (hQ : Q.Ok)
    (hn : PolyU Q.par n) (len : ∀ j, (l j).length = n (Q.π j)) (hl : Poly Q.all l) (hs : Poly Q.all s)
    (hf : let Q' := Q.ext (fun j => X j × Y j) fun j p => ∃ u v, l j = u ++ p.1 :: v ∧
        (Alg.forEach u (s j) (f j)).Out ⊤ p.2
      Q'.Ok → HReversed Q' a o N c R fun p => f p.1 p.2.1.1 p.2.1.2)
    (small : Small Q.all Y fun j y => ∃ u v, l j = u ++ v ∧ (Alg.forEach u (s j) (f j)).Out ⊤ y) :
    HReversed Q a o N (fun i => n i * c i) R fun j => .forEach (l j) (s j) (f j) := by
  classical
  obtain ⟨r, D, follows, round, regs⟩ := hf (hQ.ext (((Small.mem hl).prod small).mono
    fun _ _ ⟨u, _, e, out⟩ => ⟨by simp [e], u, _, e, out⟩))
  let P j (i : ℕ) := (Alg.forEach ((l j).take i) (s j) (f j)).Out ⊤
  have split j i (h : i < (l j).length) : l j = (l j).take i ++ (l j)[i] :: (l j).drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons h, List.take_append_drop]
  let L j ⦃a o⦄ (𝓢 : Socket a o) i y : Caller 𝓢.W (r (Q.π j)) (Y j) :=
    if h : i < (l j).length ∧ P j i y then D ⟨j, ((l j)[i], y), _, _, split j i h.1, h.2⟩ 𝓢 else void
  have same j a o (𝓢 : Socket a o) i y h (out : P j i y) :
      D ⟨j, ((l j)[i], y), _, _, split j i h, out⟩ 𝓢 = L j 𝓢 i y := by simp only [L, h, out, and_self, dite_true]
  have states {Q' : QCtx} {φ} (le : Q'.all.Le Q.all φ) {i : Q'.all.ι → ℕ} :
      Q'.Occ (fun j => Y (φ j)) fun j => P (φ j) (i j) :=
    .of_small ((small.le le).mono fun _ _ out => ⟨_, _, (List.take_append_drop ..).symm, out⟩)
  let Q' := (Q.round n).ext (fun p => Y p.1) fun p => P p.1 p.2.1.n
  have lt (p : Q'.all.ι) : p.1.2.1.n < (l p.1.1).length := len _ ▸ p.1.2.2
  have item : Poly Q'.all fun p => (l p.1.1)[p.1.2.1.n]'(lt p) :=
    ((Poly.list_drop_un Poly.var.weaken hl.weaken⁺).list_head (h := fun p => by simpa using lt p)).congr
      fun _ => List.head_drop ..
  have each := round.via (Q := Q') ((hQ.round n).ext (states Ctx.Le.refl.ext).small) (φ₀ := fun p => p.1)
    (φ := fun p => ⟨p.1.1, (_, p.2.1), _, _, split _ _ (lt p), p.2.2⟩)
    ⟨fun _ => rfl, Ctx.Le.refl.ext, Ctx.Le.refl.ext.ext.cut (item.mk .var) _⟩
    (R' := fun 𝓑 p => L p.1.1 (𝓑.socket (a (Q.π p.1.1)) (o (Q.π p.1.1))) p.1.2.1.n p.2.1)
    fun _ p => heq_of_eq (same _ _ _ _ _ _ (lt p) p.2.2)
  have all := (HCalls.pure (a := a) (o := o) hQ hs (states .refl (i := 0)) fun _ => Alg.Out.stop rfl).iter (P := P)
    (S := fun j _ => Y j) (L := fun 𝓑 j => L j (𝓑.socket (a (Q.π j)) (o (Q.π j)))) (N' := (N · + 2)) (c' := c)
    hn round.regs (each.imp (states (Q' := Q') Ctx.Le.refl.ext⁺ (i := fun p => p.1.2.1.n + 1)) fun p _ out => ?_)
    (states Ctx.Le.refl.ext)
  · refine ⟨fun i => 0 + n i * r i,
      fun j _ _ 𝓢 => Caller.iter (S := fun _ => Y j) (.of (.pure (s j))) (L j 𝓢) (n (Q.π j)),
      fun j _ _ 𝓢 => .forEach (len j) fun i h y out => ?_,
      (all.imp (.of_small (small.mono fun _ _ out => ⟨_, [], by simp, out⟩)) fun j y out => ?_).mono
        (((PBd.const 8).mul hn.bd).add (.const 1)) (fun i => by nlinarith [(n i * N i).zero_le]) fun _ => by simp,
      fun i => (Nat.zero_add _).trans_le (Nat.mul_le_mul_left _ (regs i))⟩
    · exact same j _ _ 𝓢 i y h out ▸ follows ⟨j, (_, y), _, _, split j i h, out⟩ _ _ 𝓢
    · simpa [P, ← len] using out
  · unfold P
    rw [List.take_succ_eq_append_getElem (lt p)]
    exact Alg.out_forEach_snoc p.2.2 out

/-- One execution for each index. -/
theorem tab {f : ∀ j, Fin (n (Q.π j)) → Alg (S (Q.π j)) (Y j)} (hQ : Q.Ok) (hn : PolyU Q.par n)
    (hf : (Q.ext (fun j => Fin (n (Q.π j))) ⊤).Ok →
      HReversed (Q.ext (fun j => Fin (n (Q.π j))) ⊤) a o N c R fun p => f p.1 p.2.1) :
    HReversed Q a o N (fun i => n i * c i) R fun j => .tab (f j) := by
  have list : Poly Q.all fun j => (Enumeration.list : List (Fin (n (Q.π j)))) := PolyEnum.fin (hQ.poly hn)
  have index : Small Q.all (fun j => Fin (n (Q.π j))) ⊤ := (Small.mem list).mono fun _ x _ => Enumeration.complete x
  replace hf := hf (hQ.ext index)
  have states : Small Q.all (fun j => List (Y j)) fun j y =>
      ∃ u v, Enumeration.list = u ++ v ∧ (Alg.mapA u (f j)).Out ⊤ y := by
    refine ((index.bind hf.small).list list.leafCount).mono fun j y ⟨u, v, e, out⟩ => ⟨?_, fun z hz => ?_⟩
    · exact ((Alg.out_mapA out).length_eq.ge.trans (by simp [e])).trans (length_lt_leafCount _).le
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
      exact ⟨_, trivial, (Alg.out_mapA out).get ((Alg.out_mapA out).length_eq ▸ hk) hk⟩
  have all := forEach (f := fun j x acc => (f j x).bind fun y => .pure (acc ++ [y])) hQ hn
    (fun _ => Enumeration.card_fin _)
    list .nil (fun ok =>
      have one := hf.feed (f := f) ok Poly.var.fst fun _ => trivial
      one.bind (k := fun (p : (Q.ext ..).all.ι) y => .pure (p.2.1.2 ++ [y]))
        (pure one.next (Poly.var.weaken.snd.list_append (Poly.var.cons .nil)))) states
  have length (p : (Q.ext _ fun j => (Alg.mapA Enumeration.list (f j)).Out ⊤).all.ι) :
      p.2.1.length = Enumeration.card (Fin (n (Q.π p.1))) := (Alg.out_mapA p.2.2).length_eq.symm
  refine (all.bind (.congr (pure all.next ?_) fun p => by rw [dite_eq_left (length p)])).mono fun _ => by simp
  exact Poly.pairs.1 ((list.weaken.list_zip .var).congr fun p => List.ext_getElem
    (by simp [length p, Enumeration.card]) fun k _ _ => by simp [Enumeration.nodup.idxOf_getElem])

end HReversed

/-! ## The unit -/

/-- The context of the part that follows the Hadamard gates: the input and the fair bits. -/
abbrev QCtx.drawn (Γ : Ctx) (a' len : Γ.ι → ℕ) : QCtx :=
  ((QCtx.of Γ).ext (fun i => Fin (a' i) → Bool) ⊤).ext (fun j => Fin (len j.1) → Bool) ⊤

variable {Γ : Ctx} {a o N c a' o' len : Γ.ι → ℕ} (hΓ : (QCtx.of Γ).Ok) (ha' : PolyU Γ a') (hl : PolyU Γ len)
include hΓ ha' hl

theorem QCtx.Ok.drawn : (QCtx.drawn Γ a' len).Ok :=
  have input := hΓ.ext (QCtx.Reg.pi (Q := .of Γ) (.fin ha') .bool)
  input.ext (QCtx.Reg.pi (.fin (input.poly hl)) .bool)

/-- A unit draws `len` fair bits, follows the text `t` and writes its output `y` as `code y`. -/
theorem HReversed.exists_unit [HMode] [Phase] [Among] {S : Γ.ι → Interface} {r₀ : ℕ}
    {R : ∀ i ⦃a o⦄ (𝓢 : Socket a o) q, Caller 𝓢.W r₀ ((S i).Answer q)} {Y : Γ.ι → Type} [∀ i, Enc (Y i)]
    [∀ i, Enc.Injective (Y i)] {t : ∀ i, (Fin (a' i) → Bool) → (Fin (len i) → Bool) → Alg (S i) (Y i)}
    {P : ∀ i, Y i → Prop} {code : ∀ i, Y i → Fin (o' i) → Bool} (ho' : PolyU Γ o')
    (h : HReversed (.drawn Γ a' len) a o N c R fun j => t j.1.1 j.1.2.1 j.2.1) (small : Small Γ Y P)
    (mem : ∀ i x ω y, (t i x ω).Out ⊤ y → P i y) (hcode : Poly (Γ.ext Y P) fun p => code p.1 p.2.1) :
    ∃ T : ∀ i, HUnit (a' i) (o' i), Poly Γ T ∧ (∃ m, PBd Γ m ∧ ∀ i, (T i).cost ≤ (N i + 1) * m i) ∧
      ∀ i, ∃ wf : (T i).WF (a i) (o i), ((T i).calls ≤ c i ∧ (T i).r ≤ c i) ∧
        (∃ (r : ℕ) (C : ∀ ⦃a o⦄ (𝓢 : Socket a o), _ → _ → Caller 𝓢.W r (Y i)),
          (∀ a o (𝓢 : Socket a o) x ω, (t i x ω).Reversed (R i 𝓢) (C 𝓢 x ω)) ∧ Builds (a i) (o i)
            (purification fun _ _ 𝓢 x => ((Caller.of (.coins (len i))).bind (C 𝓢 x)).map (code i)) (T i)) ∧
        ∀ β K, (∀ q, (R i ((Plug.single β).socket (a i) (o i)) q).HasLaw (W := β.W) β.adv (K q)) → Among.ok β.env →
          ∀ x κ, (∀ ω, (t i x ω).Dist (.one K) (κ ω)) →
            ((T i).box wf β).law x = ((PMF.uniformOfFintype _).bind κ).map (code i) := by
  let Q := (QCtx.of Γ).ext (fun i => Fin (a' i) → Bool) ⊤
  have hQ : Q.Ok := hΓ.ext (QCtx.Reg.pi (Q := .of Γ) (.fin ha') .bool)
  have coins : Q.Occ (fun j => Fin (len j.1) → Bool) ⊤ := .of_small (QCtx.Reg.pi (.fin (hQ.poly hl)) .bool)
  have outputs : Q.Occ (fun j => Y j.1) fun j => P j.1 := .of_small small.weaken
  obtain ⟨r, C, follows, inner, regs⟩ := h
  have circuit := ((HCalls.of (.coins hQ hl) coins fun _ _ _ => trivial).bind (Q := Q) (r' := r)
    (L := fun 𝓑 j ω => C ⟨j, ω, trivial⟩ (𝓑.socket (a j.1) (o j.1))) (inner.imp outputs.weaken fun _ => mem _ _ _)
    outputs).map (f := fun j => code j.1) (hcode.le Ctx.Le.refl.ext.under) (P' := ⊤)
    (.of_small (QCtx.Reg.pi (.fin (hQ.poly ho')) .bool)) fun _ _ _ => trivial
  obtain ⟨T, hT, ⟨m, hm, cost⟩, spec⟩ := circuit.purified (R := fun i _ _ 𝓢 x => ((Caller.of (.coins (len i))).bind
    fun ω => C ⟨⟨i, x, trivial⟩, ω, trivial⟩ 𝓢).map (code i)) hΓ ha' ho'
  refine ⟨T, hT, ⟨_, (PBd.const 9).mul hm, fun i => (cost i).trans
    ((Nat.mul_le_mul_right _ (by omega)).trans_eq (mul_assoc ..))⟩, fun i => ?_⟩
  obtain ⟨wf, ⟨calls, registers⟩, builds, law⟩ := spec i
  refine ⟨wf, ⟨calls.trans_eq (Nat.zero_add _), registers.trans_le ((Nat.zero_add _).trans_le (regs i))⟩,
    ⟨r i, fun _ _ 𝓢 x ω => C ⟨⟨i, x, trivial⟩, ω, trivial⟩ 𝓢,
      fun _ _ _ x ω => follows ⟨⟨i, x, trivial⟩, ω, trivial⟩ _ _ _, builds⟩, fun β K laws env x κ dist => ?_⟩
  have rest ω := (follows ⟨⟨i, x, trivial⟩, ω, trivial⟩ _ _ _).hasLaw (W := β.W) β.nsq_adv laws (dist ω)
  exact law β x _ (((Caller.HasLaw.of (.coins (len i))).bind β.nsq_adv fun ω _ => rest ω).map _) env

end QL
