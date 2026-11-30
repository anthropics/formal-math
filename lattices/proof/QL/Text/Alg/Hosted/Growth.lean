/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Hosted.Basic

/-! # Hosts whose memory grows by a bounded amount in each call -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S S' : Interface} {σ α : Type} {ans : AllowedAnswers S} {ans' : AllowedAnswers S'} {t : Alg S α}
  {h : Host S S' σ} {I : σ → Prop} {s : σ} {μ : σ → ℕ} {m B : ℕ}
  (hh : Serves ans t ans' h I) (hs : I s)
  (grow : ∀ q s, t.Asked ans q → I s → (h q s).Sure ans' fun o => ∀ r ∈ o, μ r.2 ≤ μ s + m)
  (calls : t.wp ((Laws.on ans).fn fun _ => m) 0 0 ≤ B)

include grow in
/-- If the memory grows by at most `m` in a call, the price `m` of the call pays for its growth. -/
private theorem size_le {q r} (asked : t.Asked ans q) (hs : I s) (o : (h q s).Out ans' (some r)) (right : ans q r.1)
    (f) : μ r.2 + f r.1 ≤ μ s + (Laws.on ans).fn (fun _ => m) q f :=
  have : (μ r.2 : ℝ≥0∞) ≤ μ s + m := mod_cast grow q s asked hs _ o r rfl
  (add_le_add_left this _).trans ((add_assoc ..).trans_le (add_le_add_right (Laws.le_fn_on (p := fun _ => m) right) _))

include hh hs grow calls

/-- If calls and outputs are free while the memory is at most `μ s + B`, the value of the hosted text is `0`. -/
private theorem wp_eq_zero {p : S'.Query → ℝ≥0∞} {g} (none : g none = 0)
    (hg : ∀ r : α × σ, μ r.2 ≤ μ s + B → g (some r) = 0) (hp : ∀ q s', t.Asked ans q → I s' →
      μ s' ≤ μ s + B → (h q s').Asks ans' (p · = 0)) : (t.hosted h s).wp ((Laws.on ans').fn p) 0 g ≤ 0 := by
  -- the memory `s'` and what the calls that remain pay for stay below the bound
  let Within (v : ℝ≥0∞) s' := I s' ∧ μ s' + v ≤ (μ s + B : ℕ)
  have fewer {v v' s'} (le : v ≤ v') : ⨅ _ : Within v s', (0 : ℝ≥0∞) ≤ ⨅ _ : Within v' s', 0 :=
    le_iInf fun h => iInf_le _ ⟨h.1, (add_le_add_right le _).trans h.2⟩
  refine (wp_hosted none).trans_le ((wp_le_map_marked (ans := ans) (E := (Laws.on ans).fn fun _ => m) (g := 0) (τ := 0)
    (φ := fun v s' => ⨅ _ : Within v s', (0 : ℝ≥0∞)) (good_on ..).top
    (mono := fun _ _ le _ => fewer le) (hτ := fun _ _ => (zero_add _).trans_le (fewer le_add_self))
    (marks := fun _ _ _ => id) (hq := fun q asked u v le s' => le_iInf fun within => ?_)
    (h := fun a _ s' => le_iInf fun within => (hg (a, s') (Nat.cast_le.1 (le_self_add.trans within.2))).le) s).trans
      (iInf_le _ ⟨hs, (add_le_add_right calls _).trans_eq (Nat.cast_add ..).symm⟩))
  obtain ⟨hs', few⟩ := within
  refine (wp_le (c := 0) (g := 0) (good_on ans' 0) le_rfl (fun q' o _ => ?_) ?_).trans (by simp [wp_zero])
  · simp [Laws.fn, hp q s' asked hs' (Nat.cast_le.1 (le_self_add.trans few)) q' o]
  · rintro (_ | r) out
    · simp
    obtain ⟨right, inv⟩ := hh q s' asked hs' _ out r rfl
    exact ((le _ right _).trans (iInf_le _ ⟨inv, (size_le grow asked hs' out right _).trans few⟩)).trans zero_le

/-- A valuation `F` that knows the memories of size at most `μ s + B` only, and values a call as the host does. -/
theorem wp_le_hosted {ω : Type} {M : Marking (ω → ℝ≥0∞)} {E' : FnT S' ω} {y y' : ℝ≥0∞} {g}
    {F : FnT S ({s' // I s' ∧ μ s' ≤ μ s + B} × ω)} {f} (hE' : E'.Good ans') (hy : y ≤ y')
    (hq : ∀ q, t.Asked ans q → ∀ u p, F q u p ≤
      (h q p.1).wp E' y' (fun o ν => o.elim (g none ν) fun r => ⨅ (s') (_ : s'.1 = r.2), u r.1 (s', ν)) p.2)
    (hf : ∀ a, t.Out ans a → ∀ p, f a p ≤ g (some (a, p.1)) p.2) (ν) :
    @wp _ _ _ _ (M.beside _) F y _ t f (⟨s, hs, le_self_add⟩, ν) ≤ (t.hosted h s).wp E' y' g ν := by
  rw [wp_hosted rfl]
  -- the memory and what the calls that remain pay for stay below the bound
  refine (wp_le_map₂ (ans := ans) (m := M.pi σ) (F := F) (f := f) (g := 0) (τ := 0)
    (g' := fun a s => g (some (a, s))) (E := (Laws.on ans).fn fun _ => m) (E' := h.fn E' y' (g none))
    (φ := fun (v : ℝ≥0∞) (w : σ → ω → ℝ≥0∞) p => ⨅ _ : μ p.1 + v ≤ (μ s + B : ℕ), w p.1 p.2)
    (good_on ..).top (Host.good_fn hE')
    (mono := fun le le' p => le_iInf fun h => iInf_le_of_le ((add_le_add_right le _).trans h) (le' _ _))
    (hτ := fun _ _ p => le_iInf fun h => add_le_add hy (iInf_le _ ((add_le_add_right le_add_self _).trans h)))
    (marks := fun x _ _ _ le p => le_iInf fun h => ?_)
    (hq := fun q asked u v w le p => le_iInf fun few => (hq q asked u p).trans (wp_mono hE' ?_ p.2))
    (h := fun a o p => le_iInf fun _ => hf a o p) _).trans
      (iInf_le _ ((add_le_add_right calls _).trans_eq (Nat.cast_add ..).symm))
  · exact M.mono_apply x (fun ν => (le (p.1, ν)).trans (iInf_le _ h)) p.2
  rintro (_ | r) out ν
  · exact le_rfl
  obtain ⟨right, inv⟩ := hh q _ asked p.1.2.1 _ out r rfl
  have few := (size_le grow asked p.1.2.1 out right _).trans few
  exact iInf₂_le_of_le ⟨r.2, inv, Nat.cast_le.1 (le_self_add.trans few)⟩ rfl ((le _ right _).trans (iInf_le _ few))

/-- The memory grows by at most the total price of the calls. -/
theorem size_hosted : (t.hosted h s).Sure ans' fun o => ∀ r ∈ o, μ r.2 ≤ μ s + B := by
  rintro _ o r rfl
  by_contra large
  have := o.le_wp_on.trans (wp_eq_zero hh hs grow calls (p := 0)
    (g := fun o => o.elim 0 fun r => if μ r.2 ≤ μ s + B then 0 else 1) rfl (fun _ h => ite_eq_left h)
    fun _ _ _ _ _ _ _ => rfl)
  simp [large] at this

omit grow calls in
/-- The memory grows by at most one with each call. -/
theorem count_hosted (grow : ∀ q s, t.Asked ans q → I s → (h q s).Sure ans' fun o => ∀ r ∈ o, μ r.2 ≤ μ s + 1)
    (count : t.callCount ans ≤ B) : (t.hosted h s).Sure ans' fun o => ∀ r ∈ o, μ r.2 ≤ μ s + B :=
  size_hosted hh hs grow (by simpa [callCount, Pi.one_def] using count)

theorem asks_hosted_of_le {ok} (ha : ∀ q s', t.Asked ans q → I s' → μ s' ≤ μ s + B → (h q s').Asks ans' ok) :
    (t.hosted h s).Asks ans' ok :=
  asks_iff_wp.2 (wp_eq_zero hh hs grow calls rfl (fun _ _ => rfl)
    fun q s' asked hs' few q' o => by simpa using ha q s' asked hs' few q' o)

end QL.Alg
