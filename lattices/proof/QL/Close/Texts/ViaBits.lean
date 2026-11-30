/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Data.Index.Words
import QL.Run.Short.Tactic
import QL.Text.Alg.Semantics.Walk
public import QL.Run.Texts.Sampling
public import QL.Data.Read.Decode
public import QL.Close.Short.Words
import QL.Prob.Uniform.Words

/-! # Random bits from the coin, and queries as strings of bits -/

public section

open scoped ENNReal

namespace QL

open Alg

/-- `n` random bits: the first bits of `n` coins. -/
@[expose] def flips (n : ℕ) : Alg bitSig (Fin n → Bool) :=
  (forEach (List.range n) [] fun _ l => (ask (S := bitSig) none).bind fun w => .pure (l ++ [w.headD false])).bind
    fun l => .pure fun i => l.getD i false

variable {W : ℕ} {law : BitVec W → Set (PMF (BitVec W))}

private theorem wp_coin (F : Bool → ℝ≥0∞) :
    (bitLaws law).fn 0 none (fun w => F (w.headD false)) ≤ ∑' c, PMF.uniformOfFintype Bool c * F c := by
  refine (Laws.fn_le ?_).trans_eq (zero_add _)
  rintro _ rfl
  rw [PMF.tsum_map_mul, ← tsum_low_bit]
  exact (tsum_congr fun a => congrArg (_ * F ·) (headD_bitList a)).le

theorem asks_flips {n} {ans : AllowedAnswers bitSig} : (flips n).Asks ans (· = none) :=
  .bind (.forEach (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial)
    fun _ _ _ _ _ _ => .bind (.ask rfl) fun _ _ => .pure) fun _ _ => .pure

/-- The bits are fair. -/
theorem wp_flips (n : ℕ) (f) : (flips n).wp ((bitLaws law).fn 0) 0 f ≤ Laws.fair.fn 0 n f := by
  have key (v : List ℕ) (l : List Bool) (F : List Bool → ℝ≥0∞) : (forEach v l fun _ l => (ask (S := bitSig) none).bind
      fun w => .pure (l ++ [w.headD false])).wp ((bitLaws law).fn 0) 0 F ≤
        ∑' b, PMF.uniformOfFintype (Fin v.length → Bool) b * F (l ++ List.ofFn b) := by
    induction v generalizing l with
    | nil => simp [wp_forEach_nil ((bitLaws law).good 0)]
    | cons y v ih =>
      rw [wp_forEach_cons ((bitLaws law).good 0), zero_add, List.length_cons,
        tsum_uniform (Fin.consEquiv fun _ => Bool)]
      refine (wp_coin fun c => Alg.wp _ 0 (forEach v (l ++ [c]) _) F).trans
        (ENNReal.tsum_le_tsum fun c => mul_le_mul_right ((ih _).trans_eq ?_) _)
      simp [Fin.consEquiv, List.ofFn_succ]
  refine (key _ _ _).trans (le_trans (le_of_eq ?_) (Laws.le_fn (L := .fair) rfl))
  have e (m) (h : m = n) : ∑' b, PMF.uniformOfFintype (Fin m → Bool) b * f (fun i => (List.ofFn b).getD i false) =
      ∑' b, PMF.uniformOfFintype (Fin n → Bool) b * f b := by subst h; simp
  simpa using e _ List.length_range

/-- Each bit costs a round and a coin. -/
theorem wp_flips_le (L : Laws bitSig) (p) (τ : ℝ≥0∞) (n : ℕ) :
    (flips n).wp (L.fn p) τ 0 ≤ τ + n * (τ + p none) := by
  have rounds := wp_forEach_le (l := List.range n) (s := []) (τ := τ) (L.good p) (fun _ _ => True) trivial
    (k := fun _ l => (ask (S := bitSig) none).bind fun w => .pure (l ++ [w.headD false]))
    (fun _ _ _ _ _ _ _ _ => trivial) fun _ _ _ _ _ _ => wp_ask_le L p τ none
  rwa [List.length_range] at rounds

variable {Γ : Ctx} {W : Γ.ι → ℕ} {allowed : ∀ i, BitVec (W i) → BitVec (W i) → Prop} {pace : Pace}

theorem Feas.flips {n : Γ.ι → ℕ} (hn : PolyU Γ n) : Feas Γ (fun i => bitAns (allowed i)) fun i => flips (n i) := by
  refine .bind (.forEach (fun _ u l => l.length = u.length) (fun _ => rfl) ?_ (.mono (.length_le hn.bd) ?_)
    (.list_range hn) .nil
    (.bind (.ask (PolyT.const _) (.length_eq (.const 64))) (by poly))) (.pure (.lam (.fin hn.weaken) ?_))
  · rintro i u x v l - e _ ⟨w, -, rfl⟩; simp [e]
  · rintro i l ⟨u, v, e, e'⟩
    have := congrArg List.length e
    simp at this; omega
  · poly

/-- The calls for bits. -/
theorem Feas.flips_query {P : Γ.ι → ℕ → Prop} :
    Feas (Γ.query (fun _ => coinSig) P) (fun p => bitAns (allowed p.1)) fun p => QL.flips p.2.1 :=
  .flips (@Poly.var _ _ (fun _ => ⟨InterfaceCode.q (S := coinSig)⟩) _)

/-- A query on words of polynomial length. -/
theorem Feas.ask_word {q : Γ.ι → List Bool} (hq : Poly Γ q) (hW : PBd Γ W) :
    Feas Γ (fun i => bitAns (allowed i)) fun i => Alg.ask (S := bitSig) (some (q i)) := by
  refine .ask hq.some ((Small.length_eq hW).mono ?_)
  rintro _ _ ⟨a, rfl, -⟩
  exact List.length_ofFn

end QL
