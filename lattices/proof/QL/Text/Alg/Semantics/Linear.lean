/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Semantics.Transfer
public import QL.Prob.Coupling.Functional

/-! # Sums and multiples of numbers; calls that are valued as upper expectations -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S S' : Interface} {α β : Type} {ans : AllowedAnswers S} {E E' E'' : Fn S} {τ τ' τ'' c x : ℝ≥0∞} {t : Alg S α}
  {f g : α → ℝ≥0∞} {L : Laws S} {p : S.Query → ℝ≥0∞}

theorem wp_mono_laws {L' : Laws S} {p'} (h : ∀ q, L q ⊆ L' q) (hp : p ≤ p') (hτ : τ ≤ τ') :
    t.wp (L.fn p) τ f ≤ t.wp (L'.fn p') τ' f := wp_mono_fn (L'.good p') hτ fun q _ _ => Laws.fn_mono (h q) (hp q)

theorem wp_le_wp_on (h : ∀ q a, L.ans q a → ans q a) {p τ f} :
    t.wp (L.fn p) τ f ≤ t.wp ((Laws.on ans).fn p) τ f :=
  wp_mono_laws (fun q μ hμ a ha => h q a ⟨μ, hμ, ha⟩) le_rfl le_rfl

theorem wp_on_le_top {p τ f} : t.wp ((Laws.on ans).fn p) τ f ≤ t.wp ((Laws.on ⊤).fn p) τ f :=
  wp_le_wp_on fun _ _ _ => trivial

theorem wp_add (hE : E.Good ans) (hτ : τ ≤ τ' + τ'') (hq : ∀ q f g, E q (f + g) ≤ E' q f + E'' q g) :
    t.wp E τ (f + g) ≤ t.wp E' τ' f + t.wp E'' τ'' g := by
  induction t with
  | pure a => exact le_rfl
  | note => exact le_rfl
  | ask q => exact hq q f g
  | bind t k ih ih' => exact (wp_mono hE fun a _ => ih' a).trans ih
  | loop b s ih =>
    conv_rhs => simp only [wp, ENNReal.add_iInf, ENNReal.iInf_add]
    refine le_iInf₂ fun Y hY => le_iInf₂ fun X hX => wp_loop_le (X + Y) (fun s => ?_) s
    rw [show Sum.elim (X + Y) (f + g) = Sum.elim X f + Sum.elim Y g from funext fun x => by cases x <;> rfl]
    exact (add_le_add hτ (ih s)).trans ((add_add_add_comm ..).le.trans (add_le_add (hX s) (hY s)))

theorem wp_mul (hE : E.Good ans) (hE' : E'.Good ans) (hτ : τ ≤ c * τ') (hq : ∀ q f, E q (c • f) ≤ c * E' q f) :
    t.wp E τ (c • f) ≤ c * t.wp E' τ' f :=
  have scaled q f g (h : ∀ a, ans q a → f a ≤ c * g a) : E q f ≤ c * E' q g :=
    (hE.le q f (c • g) 0 (by simpa using h)).trans ((zero_add _).trans_le (hq q g))
  wp_le_map (φ := (c * ·)) hE' (fun _ _ h => mul_le_mul_right h c)
    (fun _ => (add_le_add_left hτ _).trans (mul_add ..).ge) (fun q _ => scaled q) fun _ _ => le_rfl

/-- The cost and the value at the output, apart. -/
theorem wp_le_cost_add : t.wp (L.fn p) τ f ≤ t.wp (L.fn p) τ 0 + t.wp (L.fn 0) 0 f := by
  simpa using wp_add (f := 0) (g := f) (L.good (p + 0)) (add_zero τ).ge fun _ _ _ => Laws.fn_add

/-- All prices multiplied by `c`. -/
theorem wp_smul_le : t.wp (L.fn (c • p)) (c * τ) (c • f) ≤ c * t.wp (L.fn p) τ f :=
  wp_mul (L.good _) (L.good _) le_rfl fun _ _ => Laws.fn_mul c

/-- The same if only the calls are paid for. -/
theorem wp_smul_price_le : t.wp (L.fn (c • p)) 0 0 ≤ c * t.wp (L.fn p) 0 0 := by
  simpa using wp_smul_le (t := t) (L := L) (c := c) (p := p) (τ := 0) (f := 0)

theorem wp_zero : t.wp (L.fn 0) 0 0 = 0 := by
  simpa using wp_smul_le (t := t) (L := L) (c := 0) (p := 0) (τ := 0) (f := 0)

/-- `E` values the calls as upper expectations do. -/
class Upper (E : Fn S) (ans : outParam (AllowedAnswers S)) : Prop where
  good : E.Good ans
  mul : ∀ q (c : ℝ≥0∞) f, E q (c • f) ≤ c * E q f
  tsum : ∀ q (f : ℕ → S.Answer q → ℝ≥0∞), E q (fun a => ∑' i, f i a) ≤ ∑' i, E q (f i)

instance upper_laws (L : Laws S) : Upper (L.fn 0) L.ans := by
  refine ⟨L.good 0, fun q c f => by simpa using Laws.fn_mul (L := L) (p := 0) (f := f) c, fun q f => ?_⟩
  refine (Laws.fn_le fun μ hμ => ?_).trans_eq (zero_add _)
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact ENNReal.tsum_le_tsum fun i => le_add_self.trans (Laws.le_fn hμ)

theorem Upper.wp_mul (hE : Upper E ans) (c : ℝ≥0∞) (f : α → ℝ≥0∞) : t.wp E 0 (fun a => c * f a) ≤ c * t.wp E 0 f :=
  Alg.wp_mul (f := f) hE.good hE.good (by simp) fun q => hE.mul q c

/-- Each call is valued by the largest of the values `E i`. -/
theorem Upper.iSup {ι : Type} [Nonempty ι] {E : ι → Fn S} (h : ∀ i, Upper (E i) ans) :
    Upper (fun q f => ⨆ i, E i q f) ans := by
  refine ⟨⟨fun q f g c e => iSup_le fun i => ?_⟩, fun q c f => iSup_le fun i => ?_, fun q f => iSup_le fun i => ?_⟩
  · exact ((h i).good.le q f g c e).trans (add_le_add_right (le_iSup (E · q g) i) c)
  · exact ((h i).mul q c f).trans (mul_le_mul_right (le_iSup (E · q f) i) c)
  · exact ((h i).tsum q f).trans (ENNReal.tsum_le_tsum fun j => le_iSup (E · q (f j)) i)

theorem wp_le_const [hE : Upper E ans] (h : ∀ a, t.Out ans a → f a ≤ x) : t.wp E 0 f ≤ x := by
  have z : (t.wp E 0 fun _ => 0) = 0 := by simpa using hE.wp_mul (t := t) 0 0
  exact (wp_le_add (τ := 0) (c := x) (g := fun _ => 0) hE.good (by simpa using h)).trans_eq (by rw [z, add_zero])

namespace Upper

variable (hE : Upper E ans)
include hE

theorem zero (q) : E q 0 = 0 := by simpa using hE.mul q 0 0

theorem tsum_countable {ι : Type} [Countable ι] (q) (f : ι → S.Answer q → ℝ≥0∞) :
    E q (fun a => ∑' i, f i a) ≤ ∑' i, E q (f i) := by
  obtain ⟨e, he⟩ := exists_injective_nat ι
  have h := hE.tsum q (Function.extend e f 0)
  have e₁ (a) : ∑' n, Function.extend e f 0 n a = ∑' i, f i a := by
    rw [← tsum_extend_zero he]
    exact tsum_congr fun n => Function.apply_extend (fun g : S.Answer q → ℝ≥0∞ => g a) ..
  have e₂ : ∑' n, E q (Function.extend e f 0 n) = ∑' i, E q (f i) := by
    rw [← tsum_extend_zero he]
    refine tsum_congr fun n => (Function.apply_extend (E q) ..).trans ?_
    congr 1
    funext
    exact hE.zero q
  simpa only [e₁, e₂] using h

theorem wp_tsum_countable {ι : Type} [Countable ι] (f : ι → α → ℝ≥0∞) :
    t.wp E 0 (fun a => ∑' i, f i a) ≤ ∑' i, t.wp E 0 (f i) := by
  induction t with
  | pure a => exact le_rfl
  | note => exact le_rfl
  | ask q => exact hE.tsum_countable q f
  | bind t k ih ih' => exact (wp_mono hE.good fun a _ => ih' a f).trans (ih _)
  | loop b s ih =>
    refine wp_loop_le (fun s => ∑' i, (loop b s).wp E 0 (f i)) (fun s => ?_) s
    rw [show Sum.elim (fun s => ∑' i, (loop b s).wp E 0 (f i)) (fun a => ∑' i, f i a) =
      fun y => ∑' i, Sum.elim (fun s => (loop b s).wp E 0 (f i)) (f i) y from funext fun y => by cases y <;> rfl,
        zero_add]
    exact (ih s _).trans (ENNReal.tsum_le_tsum fun i => le_add_self.trans (le_wp_loop hE.good b (f i) s))

theorem wp_add (f g : α → ℝ≥0∞) : t.wp E 0 (f + g) ≤ t.wp E 0 f + t.wp E 0 g := by
  simpa [tsum_fintype, Pi.add_def] using hE.wp_tsum_countable (t := t) fun b : Bool => cond b f g

/-- A discrete random choice that comes later may be made first. -/
theorem wp_tsum (ν : PMF β) (f : β → α → ℝ≥0∞) :
    t.wp E 0 (fun a => ∑' b, ν b * f b a) ≤ ∑' b, ν b * t.wp E 0 (f b) := by
  have : Countable ν.support := ν.support_countable
  have e (g : β → ℝ≥0∞) : ∑' b, ν b * g b = ∑' b : ν.support, ν b * g b :=
    (tsum_subtype_eq_of_support_subset (f := fun b => ν b * g b) (s := ν.support) fun b hb =>
      left_ne_zero_of_mul hb).symm
  simp only [e]
  exact (hE.wp_tsum_countable _).trans (ENNReal.tsum_le_tsum fun b => hE.wp_mul _ _)

theorem subst {h : ∀ q : S'.Query, Alg S (S'.Answer q)} : Upper (fun q => (h q).wp E 0) fun q => (h q).Out ans :=
  ⟨hE.good.subst h, fun _ c f => hE.wp_mul c f, fun _ f => hE.wp_tsum_countable f⟩

theorem affine : Expect.Affine (t.wp E 0) := fun f g x y _ le =>
  calc t.wp E 0 f ≤ t.wp E 0 ((fun a => x * g a) + fun _ => y) := wp_mono hE.good fun a _ => le a
    _ ≤ x * t.wp E 0 g + y := (hE.wp_add ..).trans (add_le_add (hE.wp_mul ..) (wp_le_const fun _ _ => le_rfl))

theorem sub : Expect.Sub (t.wp E 0) := fun _ hf => wp_le_const fun a _ => hf a

end Upper

end QL.Alg
