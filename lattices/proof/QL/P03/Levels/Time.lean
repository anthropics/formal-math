/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Levels.Alg
import QL.Text.Alg.Value.Compute
import QL.Run.Texts.Repeat
import QL.Algo.Lattice.Basis.Poly

/-! # Paper 3, Theorem 16.3: the steps between the calls take polynomial time; the numbers of calls -/

public section

namespace QL.P03

open P02 QL.Draw Euclid Matrix Real Alg
open scoped ENNReal

/-- The numbers and the input are computed. -/
structure LvGiven (Γ : Ctx) {n : Γ.ι → ℕ} (P : Γ.ι → Lv) (B : ∀ i, QMat (n i)) (T : Γ.ι → ℚ) : Prop where
  hm : PolyU Γ fun i => (P i).m
  hnb : PolyU Γ fun i => (P i).nb
  hd : PolyU Γ fun i => ⌈1 / (P i).δ⌉₊
  hα : Poly Γ fun i => (P i).α
  hδ : Poly Γ fun i => (P i).δ
  hB : Poly Γ B
  hT : Poly Γ T
  ok : ∀ i, (P i).Ok (B i) (T i)

/-- The parameters are at hand as well. -/
structure LvCtx (Γ : Ctx) {n : Γ.ι → ℕ} (P : Γ.ι → Lv) (B : ∀ i, QMat (n i)) (T : Γ.ι → ℚ) (p : Γ.ι → ℕ) : Prop
    extends LvGiven Γ P B T where
  dual : Poly Γ fun i => dualL (cols (B i))
  σ : Poly Γ fun i => (P i).σ (T i)
  s2 : Poly Γ fun i => (P i).s2 (T i)
  lgR : PolyU Γ fun i => (P i).lgR (B i) (T i)
  ϱ : Poly Γ fun i => (P i).ϱ
  hp : PolyU Γ p
  chis : Poly Γ fun i => (P i).chis (p i)

private theorem poly_max? {Γ : Ctx} {l : Γ.ι → List ℚ} (hl : Poly Γ l) : Poly Γ fun i => (l i).max? := by
  have size (x y : ℚ) : leafCount (max x y) ≤ leafCount x + leafCount y := by
    rcases max_choice x y with e | e <;> rw [e] <;> omega
  have fold := Poly.listCases (b := fun _ => none) (f := fun _ a l => some (l.foldl max a)) hl .none
    (Poly.var.snd.foldl_grow Poly.var.fst (by poly) fun _ => size).some
  exact fold.congr fun i => by cases l i <;> rfl

namespace LvGiven

variable {Γ : Ctx} {n : Γ.ι → ℕ} {P : Γ.ι → Lv} {B : ∀ i, QMat (n i)} {T : Γ.ι → ℚ} (h : LvGiven Γ P B T)
include h

local_rules [le] LvGiven

theorem hn : PolyU Γ n := by poly

theorem cols : Poly Γ fun i => cols (B i) := by poly

theorem eps : Poly Γ fun i => (P i).eps := by poly [Lv.eps]

theorem gain : Poly Γ fun i => (P i).gain := by poly [Lv.gain]

theorem gain_bd : PBd Γ fun i => ⌈1 / (P i).gain⌉₊ :=
  (((PBd.const 4).mul h.hm.bd).mul h.hd.bd).of_le fun i => by
    simpa [Lv.gain] using Nat.ceil_div_le (4 * (P i).m) (P i).δ

theorem σ : Poly Γ fun i => (P i).σ (T i) := by poly [Lv.σ]

theorem s2 : Poly Γ fun i => (P i).s2 (T i) := by poly [Lv.s2, h.σ]

theorem dual : Poly Γ fun i => dualL (P02.cols (B i)) := poly_dualL h.hn h.cols

theorem lgR : PolyU Γ fun i => (P i).lgR (B i) (T i) := poly_lgGrid h.dual h.hnb.toPoly h.s2

theorem ϱ : Poly Γ fun i => (P i).ϱ := by poly [Lv.ϱ]

theorem steps : PolyU Γ fun i => (P i).steps :=
  .of_bd (PolyRad.natCeil (by poly)) (((PBd.const 6).mul (h.hm.bd.mul h.hd.bd)).of_le fun i => (h.ok i).steps_le)

variable {p : Γ.ι → ℕ}

private theorem ratio {j : Γ.ι → ℕ} (hp : PolyU Γ p) (hj : PolyU Γ j) : Poly Γ fun i => (P i).ratio (p i) (j i) := by
  poly [Lv.ratio]
  · refine (PBdR.natCast hj.bd).of_le fun i => ?_
    have δ0 := (h.ok i).δ_pos
    change |((_ : ℚ) : ℝ)| ≤ _
    have δ1 : ((P i).δ : ℝ) ≤ 1 := mod_cast (h.ok i).δ_le
    rw [Nat.abs_cast, abs_of_nonneg (by positivity)]
    push_cast
    grw [δ1, mul_one, div_le_self (by positivity) (by norm_num)]
  · refine .of_abs_le 1 fun i => ?_
    change |((_ : ℚ) : ℝ)| ≤ _
    simpa using Nat.cast_inv_le_one _

private theorem chis (hp : PolyU Γ p) : Poly Γ fun i => (P i).chis (p i) := by
  have ratio : Poly (Γ.ext (fun _ => ℕ) fun i j => j ∈ List.range ((P i).steps + 1)) fun y =>
      (P y.1).ratio (p y.1) y.2.1 := (h.le Ctx.Le.refl.ext).ratio hp.weaken
      (.of_bd .var (h.steps.bd.weaken.of_le fun y => Nat.le_of_lt_succ (List.mem_range.1 y.2.2)))
  poly [Lv.chis, h.steps]

/-- The parameters are computed; the dual basis, `σ`, `s²` and `p` once. -/
theorem params {k p₀ : Γ.ι → ℕ} (hk : Poly Γ k) (hp₀ : PolyU Γ p₀) :
    Poly Γ fun i => (P i).params (B i) (T i) ((P i).prec (B i) (T i) (k i) (p₀ i)) := by
  have dual := h.dual
  have width := h.σ
  have s2 : Poly Γ fun i => (P i).s2 (T i) := by poly [Lv.s2]
  have hp : PolyU Γ fun i => (P i).prec (B i) (T i) (k i) (p₀ i) :=
    poly_gridPrec h.hB width h.hα h.eps hk h.hm.toPoly hp₀
  exact dual.mk (width.mk (s2.mk ((poly_lgGrid dual h.hnb.toPoly s2).toPoly.mk (h.ϱ.mk (hp.toPoly.mk (h.chis hp))))))

/-- The parameters are read. -/
theorem ctx (hy : Poly Γ fun i => (P i).params (B i) (T i) (p i)) (hp : PBd Γ p) : LvCtx Γ P B T p :=
  have numbers := hy.snd
  ⟨h, hy.fst, numbers.fst, numbers.snd.fst, .of_bd numbers.snd.snd.fst h.lgR.bd, numbers.snd.snd.snd.fst,
    .of_bd numbers.snd.snd.snd.snd.fst hp, numbers.snd.snd.snd.snd.snd⟩

end LvGiven

namespace LvCtx

variable {Γ : Ctx} {n p : Γ.ι → ℕ} {P : Γ.ι → Lv} {B : ∀ i, QMat (n i)} {T : Γ.ι → ℚ} (h : LvCtx Γ P B T p)
include h

local_rules [le] LvCtx

variable {ans₁ : ∀ i, AllowedAnswers (embSig (n i))} {ans₂ : ∀ i, AllowedAnswers (torSig (n i))}
  {ans₃ : ∀ i, AllowedAnswers (shortSig (n i))} (h₁ : ShortAns Γ ans₁) (h₂ : ShortAns Γ ans₂) (h₃ : ShortAns Γ ans₃)
  {x u : ∀ i, QVec (n i)} {χ : Γ.ι → ℚ}

/-- The outputs of `Find` are short vectors of the dual of the lattice of `lamBasis`. -/
theorem small_found (hx : Poly Γ x) (hχ : Poly Γ χ) (mem : ∀ i, χ i ∈ (P i).chis (p i)) :
    Small Γ (fun i => Option (QVec (n i + 1))) fun i o => ∀ v ∈ o, (P i).IsFound (B i) (T i) (x i) (χ i) v := by
  have σ_pos i := (h.ok i).σ_pos (h.ok i).pos
  have χ_pos i := (h.ok i).chi_pos (mem i)
  have det i := isUnit_det_lamBasis (x := x i) (h.ok i).det (σ_pos i) (χ_pos i)
  have dual := poly_dualL h.hn.un_succ (P02.poly_cols_sq (poly_lamBasis h.hB h.σ hχ hx))
  refine (small_short h.hn.un_succ dual (r := fun i => (P i).ϱ ^ 2) (by poly [h.ϱ])).option.mono fun i o all v e => ?_
  obtain ⟨-, short, emb⟩ := all v e
  exact ⟨(mem_dualL_cols (det i)).2 ((inEmb_iff (σ_pos i) (χ_pos i) (h.ok i).det).1 emb), short⟩

/-- The outputs in case (ii) are short vectors of `X^*`. -/
theorem small_isShort :
    Small Γ (fun i => Option (QVec (n i))) fun i o => ∀ d ∈ o, (P i).IsShort (B i) (T i) d := by
  exact (small_short h.hn h.dual (r := fun i => 2 * (P i).ϱ ^ 2 / (P i).σ (T i) ^ 2)
    (by poly [h.σ, h.ϱ])).option.mono fun i o all d e => (all d e).2

/-- The pair `(w, l)` is formed once. -/
private theorem record {found : ∀ i, List (QVec (n i) × ℤ)} {y : ∀ i, QVec (n i) × ℤ} (hx : Poly Γ x)
    (hf : Poly Γ found) (hy : Poly Γ y) : Poly Γ fun i => Lv.record (B i) (x i) (found i) (y i) := by
  poly [Lv.record, poly_stops, h.dual, h.hn]

include h₁

/-- The pairs `(w, l)` of the outputs of `Find` have polynomial size. -/
private theorem small_pairs (hx : Poly Γ x) : Small Γ (fun i => QVec (n i) × ℤ) fun i y => ∃ χ ∈ (P i).chis (p i),
    ∃ v, ans₁ i (x i, χ) (some v) ∧ y = embParts ((P i).σ (T i)) χ (x i) v := by
  have find : Brisk (Γ.ext (fun _ => ℚ) fun i χ => χ ∈ (P i).chis (p i)) (fun y => ans₁ y.1)
      fun y => .ask (S := embSig _) (x y.1, y.2.1) := (h₁.le Ctx.Le.refl.ext).ask (hx.weaken.mk .var)
  have outputs := ((Small.mem h.chis).bind find.feas.small).of_leafCount_le
    (P := fun i v => ∃ χ ∈ (P i).chis (p i), ans₁ i (x i, χ) (some v))
    fun _ v ⟨χ, hχ, out⟩ => ⟨some v, ⟨χ, hχ, out⟩, Nat.le_add_left ..⟩
  have pairs := ((Small.mem h.chis).prod outputs).image (f := fun i y => embParts ((P i).σ (T i)) y.1 (x i) y.2)
    (by poly [h.hn, h.σ])
  exact pairs.mono fun _ _ ⟨χ, hχ, v, out, e⟩ => ⟨(χ, v), ⟨hχ, χ, hχ, out⟩, e⟩

theorem decode {c : ∀ i, Coset (P02.cols (B i)).length ((P i).lgR (B i) (T i))} (hc : Poly Γ c) :
    Brisk Γ ans₁ fun i => (P i).decode (B i) (T i) (p i) (c i) := by
  refine Feas.step_share (poly_gptQ_of_dual h.dual h.hn h.cols h.lgR (by poly)) fun {kept} hx => ?_
  replace h := h.le (Δ := Γ.ext _ kept) Ctx.Le.refl.ext
  replace h₁ := h₁.le (Δ := Γ.ext _ kept) Ctx.Le.refl.ext
  have lists := (h.small_pairs h₁ hx).list (.length h.chis)
  refine .bind (.forEachUntil (fun i u found => found.length ≤ u.length ∧ ∀ y ∈ found, _) (by simp) ?_
    (lists.mono fun i s ⟨u, v, e, len, all⟩ => ⟨len.trans (by simp [e]), all⟩) h.chis .nil ?_)
    (.pure (by poly [h.cols, h.lgR]))
  · rintro i u χ v s s' e ⟨len, all⟩ ⟨_ | y, out, next⟩ <;> replace next := out_step.1 next
    · cases next
      exact ⟨by simp; omega, all⟩
    · simp only [Option.elim_some, Lv.record] at next
      split_ifs at next
      cases next
      exact ⟨by simpa, List.forall_mem_append.2 ⟨all, List.forall_mem_singleton.2 ⟨χ, by simp [e], y, out, rfl⟩⟩⟩
  · exact .bind ((h₁.le Ctx.Le.refl.ext).ask (hx.weaken.mk Poly.var.fst))
      (.step _ (by poly [LvCtx.record, h.hn, h.σ]))

omit h₁ in
include h₂ in
private theorem fallback {found : ∀ i, List (QVec (n i) × ℤ)} (hu : Poly Γ u) (hx : Poly Γ x)
    (hf : Poly Γ found) : Brisk Γ ans₂ fun i => (P i).fallback (T i) (p i) (u i) (x i) (found i) := by
  have ask : Brisk (Γ.all fun i => QVec (n i) × ℚ) (fun y => ans₂ y.1) fun y => .ask (S := torSig _) y.2.1 := by
    poly [ShortAns.ask]
  have best : Poly Γ fun i => (P i).largest (T i) (p i) (u i) := poly_max? (by poly [h.chis, h.σ])
  poly [Lv.fallback, h.hn, h.σ]

private theorem trial {g : ∀ i, Klein.Ortho (cols (B i)).length}
    (draw : Brisk Γ (fun _ => ⊤) fun i => Draw.kleinFrom 0 (p i) (g i)) :
    Brisk Γ (fun i => AllowedAnswers.add ⊤ ((ans₁ i).add ((ans₂ i).add (ans₃ i)))) fun i =>
      (P i).trial (B i) (T i) (p i) (g i) := by
  refine .bind (.inl draw) (.bind (.inr (.inl ?_)) ?_)
  · exact (h.le Ctx.Le.refl.ext).decode (h₁.le Ctx.Le.refl.ext) (by poly [Lwe.residueOf, h.cols, h.lgR])
  · exact .step _ (by poly [poly_gptQ_of_dual, h.dual, h.hn, h.cols, h.lgR])

include h₂ h₃ in
theorem levels :
    Brisk Γ (fun i => AllowedAnswers.add ⊤ ((ans₁ i).add ((ans₂ i).add (ans₃ i)))) fun i =>
      (P i).levels (B i) (T i) (p i) := by
  refine brisk_gridNumbers h.hn h.cols h.s2 (h.ok · |>.gridOk) h.lgR h.dual h.hp fun le draw => ?_
  replace h := h.le le
  replace h₁ := h₁.le le
  replace h₂ := h₂.le le
  replace h₃ := h₃.le le
  have hn := h.hn
  have trial := h.trial h₁ (ans₂ := fun j => ans₂ _) (ans₃ := fun j => ans₃ _) draw
  refine .bind (.forEachUntil (fun _ _ _ => True) (by simp) (by simp) (by size) (.const _) .unit trial.weaken)
    (.sumSplit (F := fun i r => r.elim _ _) .var (.bind ?_ (.pure ?_)) (.bind ?_ (.pure (by poly))))
  · exact .inr (.inr (.inr ((h₃.le Ctx.Le.refl.ext⁺).ask (.const _))))
  · poly [toFn]
  · exact .inr (.inr (.inl ((h.le Ctx.Le.refl.ext⁺).fallback (h₂.le Ctx.Le.refl.ext⁺) (by poly) (by poly) (by poly))))

end LvCtx

/-! ## The numbers of calls -/

namespace Lv

variable {n c c' : ℕ} {P : Lv} {B : QMat n} {T : ℚ} {p : ℕ}

private theorem total_rounds {S : Interface} {α β σ : Type} {ans : AllowedAnswers S} {p : S.Query → ℕ}
    {l : List β} {s : σ} {k : β → σ → Alg S (σ ⊕ α)} {y : ℕ} (h : ∀ x s, (k x s).total ans p ≤ y) :
    (forEachUntil l s k).total ans p ≤ (l.length * y : ℕ) := by
  refine (wp_forEachUntil_le (good_on ..) (fun _ _ => True) trivial (by simp) fun _ x _ s _ _ => h x s).trans_eq ?_
  simp

theorem total_decode {ans x} : (P.decode B T p x).total ans (fun _ => c) ≤ ((P.steps + 1) * c : ℕ) :=
  (total_rounds (k := fun χ _ => (ask (S := embSig n) (_, χ)).bind _) fun _ _ => total_ask_le _).trans (by
    grw [chis, (List.dedup_sublist _).length_le]; simp)

theorem total_fallback {ans} {u x : QVec n} {l} : (P.fallback T p u x l).total ans (fun _ => c) ≤ c := by
  unfold fallback
  cases (l.map (far x u)).find? (· ≠ 0)
  · cases P.largest T p u
    exacts [zero_le, total_ask_le (S := torSig n) _]
  · exact zero_le

/-- The prices of the calls. -/
@[expose] def price (n c c' : ℕ) : (lvSig n).Query → ℕ :=
  Sum.elim 0 (Sum.elim (fun _ => c) (Sum.elim (fun _ => c) fun _ => c'))

private theorem total_trial {ans g} : (P.trial B T p g).total ans (price n c c') ≤ ((P.steps + 1) * c : ℕ) := by
  refine (total_bind_le (x := 0) ((wp_inl _).trans_le ?_) fun _ _ => ?_).trans_eq (zero_add _)
  · exact (wp_mono_laws (fun _ => le_rfl) (fun _ => Nat.cast_zero.le) le_rfl).trans wp_zero.le
  · exact (wp_inr _).trans_le ((wp_inl _).trans_le total_decode)

theorem total_levels {ans} :
    (P.levels B T p).total ans (price n c c') ≤ (nZero * ((P.steps + 1) * c) + (c' + c) : ℕ) := by
  rw [Nat.cast_add]
  refine total_bind_le (t := forEachUntil ..) ((total_rounds fun _ _ => total_trial).trans_eq (by simp)) ?_
  rintro (_ | r) -
  · exact (total_ask_le (S := lvSig n) _).trans (by simp [price])
  · exact (wp_inr _).trans_le ((wp_inr _).trans_le ((wp_inl _).trans_le (total_fallback.trans (by simp))))

/-! ## The queries -/

theorem asks_decode {ans x} : (P.decode B T p x).Asks ans (P.EmbAsk B T p) := by
  refine .step_bind (.bind (.forEachUntil (fun _ _ => True) trivial (by simp) fun _ χ _ _ e _ => ?_) fun _ _ => .pure)
  exact .bind (.ask ⟨⟨x, rfl⟩, by simp [e]⟩) fun _ _ => .step

private theorem asks_fallback (h : P.Valid) {ans} {u x : QVec n} {l} :
    (P.fallback T p u x l).Asks ans (P.TorAsk p) := by
  refine .step_bind ?_
  split
  · exact .pure
  · refine .step_bind ?_
    split
    exacts [.pure, .step_bind (.ask (h.torAsk ‹_›))]

/-- The calls that the algorithm `ℛ` makes. -/
@[expose] def Ask (P : Lv) (B : QMat n) (T : ℚ) (p : ℕ) : (lvSig n).Query → Prop :=
  Sum.elim ⊤ (Sum.elim (P.EmbAsk B T p) (Sum.elim (P.TorAsk p) ⊤))

theorem asks_levels (h : P.Valid) {ans} : (P.levels B T p).Asks ans (P.Ask B T p) := by
  refine .step_bind (.bind (.forEachUntil (fun _ _ => True) trivial (by simp) fun _ _ _ _ _ _ => ?_) ?_)
  · exact .bind (.inl fun _ _ => trivial) fun _ _ => .bind (.inr (.inl asks_decode)) fun _ _ => .step
  · rintro (_ | r) -
    · exact .bind (.inr (.inr (.inr (.ask trivial)))) fun _ _ => .pure
    · exact .bind (.inr (.inr (.inl (asks_fallback h)))) fun _ _ => .pure

end Lv

end QL.P03
