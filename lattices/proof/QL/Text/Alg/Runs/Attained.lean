/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Semantics.Wp
public import QLStatement.Base.Tie.Text.Expected
import QL.Text.Alg.Semantics.Lower

/-! # The bound `wp` is the supremum of the expectations over the oracles with history

The oracles are those of P01 Definition 9.7. This is the converse of `Alg.expectation_le_wp`; it needs that there is an
oracle in the class. -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S : Interface} {α γ : Type} {p : S.Query → ℝ≥0∞} {τ : ℝ≥0∞}

private noncomputable def exLoop (τ : ℝ≥0∞) (body : γ → History S → (γ ⊕ α → History S → ℝ≥0∞) → ℝ≥0∞)
    (F : α → History S → ℝ≥0∞) : ℕ → γ → History S → ℝ≥0∞
  | 0, _, _ => 0
  | m + 1, s, h => τ + body s h (Sum.elim (exLoop τ body F m) F)

/-- The expected cost after the history `h`, plus the expectation of `F` at the end. -/
private noncomputable def ex (p : S.Query → ℝ≥0∞) (τ : ℝ≥0∞) (O : S.Oracle) (n : ℕ) :
    {α : Type} → Alg S α → History S → (α → History S → ℝ≥0∞) → ℝ≥0∞
  | _, .pure a, h, F => F a h
  | _, .note _, h, F => F () h
  | _, .ask q, h, F => p q + ∑' a, O h q a * F a (⟨q, a⟩ :: h)
  | _, .bind t k, h, F => ex p τ O n t h fun a h => ex p τ O n (k a) h F
  | _, .loop b s, h, F => exLoop τ (fun s => ex p τ O n (b s)) F n s h

private theorem expectation_eq (O : S.Oracle) (n) (t : Alg S α) (h r F) :
    ∑' x, t.run O n h r x * ((x.history.map fun e => p e.1).sum + x.rounds * τ + x.out.elim 0 (F · x.history)) =
      (h.map fun e => p e.1).sum + r * τ + ex p τ O n t h F := by
  induction t generalizing h r with
  | pure a => exact PMF.tsum_pure_mul ..
  | note => exact PMF.tsum_pure_mul ..
  | ask q =>
    simp only [run, PMF.map, Function.comp_def, PMF.tsum_bind_mul, PMF.tsum_pure_mul, List.map_cons, List.sum_cons, ex,
      Option.elim_some, mul_add _ _ (F _ _), ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    ring
  | bind t k ih ih' =>
    rw [run, PMF.tsum_bind_mul, ex, ← ih]
    refine tsum_congr fun ⟨o, h', r'⟩ => congrArg _ ?_
    cases o; exacts [PMF.tsum_pure_mul .., ih' ..]
  | loop b s ih =>
    suffices ∀ m s h r, ∑' x, runLoop (fun s => (b s).run O n) m s h r x * ((x.history.map fun e => p e.1).sum +
      x.rounds * τ + x.out.elim 0 (F · x.history)) = (h.map fun e => p e.1).sum + r * τ +
        exLoop τ (fun s => ex p τ O n (b s)) F m s h from this n s h r
    intro m
    induction m with
    | zero => exact fun _ _ _ => PMF.tsum_pure_mul ..
    | succ m ihm =>
      intro s h r
      rw [runLoop, PMF.tsum_bind_mul, exLoop, ← add_assoc, add_assoc _ _ τ, ← add_one_mul, ← Nat.cast_add_one, ← ih]
      refine tsum_congr fun ⟨o, h', r'⟩ => congrArg _ ?_
      rcases o with _ | s' | a
      exacts [PMF.tsum_pure_mul .., ihm .., PMF.tsum_pure_mul ..]

private theorem exLoop_mono {b b' : γ → History S → (γ ⊕ α → History S → ℝ≥0∞) → ℝ≥0∞} {h F F'}
    (hb : ∀ s k G G', h <:+ k → (∀ x l, k <:+ l → G x l ≤ G' x l) → b s k G ≤ b' s k G')
    (hF : ∀ a k, h <:+ k → F a k ≤ F' a k) {m m'} (hm : m ≤ m') (s) {k} (e : h <:+ k) :
    exLoop τ b F m s k ≤ exLoop τ b' F' m' s k := by
  induction m generalizing m' s k with
  | zero => exact zero_le
  | succ m ih =>
    obtain _ | m' := m'
    · omega
    exact add_le_add_right (hb s k _ _ e fun
      | .inl s, _, e' => ih (by omega) s (e.trans e')
      | .inr a, _, e' => hF a _ (e.trans e')) τ

/-- Only the answers after the history `h` matter. -/
private theorem ex_mono {O O' : S.Oracle} {n n'} (hn : n ≤ n') (t : Alg S α) {h F F'} (hO : ∀ k, h <:+ k → O k = O' k)
    (hF : ∀ a k, h <:+ k → F a k ≤ F' a k) : ex p τ O n t h F ≤ ex p τ O' n' t h F' := by
  induction t generalizing h with
  | pure a => exact hF a h List.suffix_rfl
  | note => exact hF () h List.suffix_rfl
  | ask q =>
    rw [ex, ex, hO h List.suffix_rfl]
    gcongr with a
    exact hF _ _ (List.suffix_cons ..)
  | bind t c ih ih' =>
    exact ih hO fun a k e => ih' a (fun _ e' => hO _ (e.trans e')) fun _ _ e' => hF _ _ (e.trans e')
  | loop b s ih => exact exLoop_mono (fun s _ _ _ e => ih s fun _ e' => hO _ (e.trans e')) hF hn s List.suffix_rfl

variable {L : Laws S} {𝒪 : Set (S.Oracle)}

/-- The pairs of a bound for the rounds and an oracle of the class `𝒪`. -/
private abbrev Try (𝒪 : Set (S.Oracle)) : Type := ℕ × 𝒪

/-- `F i a k` grows with the bound and depends only on the answers after the history `k`. -/
private def Local (F : Try 𝒪 → α → History S → ℝ≥0∞) : Prop :=
  ∀ i j a k, i.1 ≤ j.1 → (∀ l, k <:+ l → i.2.1 l = j.2.1 l) → F i a k ≤ F j a k

private theorem Local.ex {F : Try 𝒪 → α → History S → ℝ≥0∞} (hF : Local F) (c : γ → Alg S α) :
    Local fun (i : Try 𝒪) a k => ex p τ i.2.1 i.1 (c a) k (F i) := fun i j _ _ hn hO =>
  ex_mono hn _ hO fun a l e => hF i j a l hn fun _ e' => hO _ (e.trans e')

/-- For all `O`, one oracle of `𝒪` answers `q` after `h` with the law `μ`, and as `O a` after the answer `a`. -/
private def Patches (𝒪 : Set (S.Oracle)) (h : History S) (q : S.Query) (μ : PMF (S.Answer q)) : Prop :=
  ∀ O : S.Answer q → Try 𝒪, ∃ O' ∈ 𝒪, O' h q = μ ∧ ∀ a l, ⟨q, a⟩ :: h <:+ l → (O a).2.1 l = O' l

private theorem patches_of_mem {O₀ : S.Oracle} (some : ∀ k q, O₀ k q ∈ L q) (h q) {μ} (hμ : μ ∈ L q) :
    Patches {O | ∀ k q, O k q ∈ L q} h q μ := fun O => by
  classical
  refine ⟨fun l => if e : ∃ a, ⟨q, a⟩ :: h <:+ l then (O e.choose).2.1 l else Function.update (O₀ l) q μ,
    fun l q' => ?_, ?_, fun a l e => ?_⟩ <;> beta_reduce
  · split_ifs
    · exact (O _).2.2 ..
    · obtain rfl | e := eq_or_ne q' q
      exacts [by simpa, Function.update_of_ne e .. ▸ some ..]
  · rw [dite_eq_right (by rintro ⟨_, e⟩; simpa using e.length_le), Function.update_self]
  · have e' : ∃ a, ⟨q, a⟩ :: h <:+ l := ⟨a, e⟩
    have := (List.suffix_of_suffix_length_le e e'.choose_spec le_rfl).eq_of_length rfl
    rw [dite_eq_left e', ← show a = e'.choose by simpa using this]

private theorem wp_le_iSup_ex [Nonempty (Try 𝒪)] {E : Fn S}
    (call : ∀ h q g x, (∀ μ, Patches 𝒪 h q μ → ∑' a, μ a * g a ≤ x) → E q g ≤ p q + x) (t : Alg S α) (h)
    {F : Try 𝒪 → α → History S → ℝ≥0∞} (hF : Local F) {g} (hg : ∀ a k, g a ≤ ⨆ i, F i a k) :
    t.wp E τ g ≤ ⨆ i : Try 𝒪, ex p τ i.2.1 i.1 t h (F i) := by
  induction t generalizing h with
  | pure a => exact hg a h
  | note => exact hg () h
  | bind t k ih ih' => exact ih h (hF.ex k) fun a l => ih' a l hF hg
  | ask q =>
    simp only [ex, ← ENNReal.add_iSup]
    refine call h q g _ fun μ patches => ?_
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s =>
      le_trans (Finset.sum_le_sum (g := fun a => ⨆ c : S.Answer q → Try 𝒪, μ a * F (c a) a (⟨q, a⟩ :: h))
      fun a _ => ?_) ((ENNReal.finsetSum_iSup fun c c' => ?_).trans_le (iSup_le fun c => ?_))
    · grw [hg a (⟨q, a⟩ :: h), ENNReal.mul_iSup]
      exact iSup_le fun i => le_iSup_of_le (fun _ => i) le_rfl
    · refine ⟨fun a => if F (c a) a (⟨q, a⟩ :: h) ≤ F (c' a) a (⟨q, a⟩ :: h) then c' a else c a, fun a => ?_⟩
      beta_reduce
      split_ifs with e
      exacts [⟨mul_le_mul_right e _, le_rfl⟩, ⟨le_rfl, mul_le_mul_right (not_le.1 e).le _⟩]
    · obtain ⟨O, hO, rfl, e⟩ := patches c
      exact le_iSup_of_le (s.sup fun a => (c a).1, ⟨O, hO⟩) ((Finset.sum_le_sum fun a ha => mul_le_mul_right
        (hF _ _ _ _ (Finset.le_sup (f := fun a => (c a).1) ha) (e a)) _).trans (ENNReal.sum_le_tsum s))
  | loop b s ih =>
    refine (wp_loop_le (fun s => ⨅ k, ⨆ i : Try 𝒪, ex p τ i.2.1 i.1 (loop b s) k (F i))
      (fun s => le_iInf fun k => ?_) s).trans (iInf_le _ h)
    grw [ih s k (F := fun i => Sum.elim (fun s k => ex p τ i.2.1 i.1 (loop b s) k (F i)) (F i)), ENNReal.add_iSup]
    · have up (i : Try 𝒪) (a l) := hF i (i.1 + 1, i.2) a l (Nat.le_succ _) fun _ _ => rfl
      exact iSup_le fun i =>
        le_iSup_of_le (i.1 + 1, i.2) (add_le_add_right (ex_mono (Nat.le_succ _) _ (fun _ _ => rfl) fun
        | .inl s, l, _ =>
          exLoop_mono (b := fun s => ex p τ i.2.1 i.1 (b s)) (b' := fun s => ex p τ i.2.1 (i.1 + 1) (b s))
            (fun _ _ _ _ _ => ex_mono (Nat.le_succ _) _ fun _ _ => rfl) (fun a l _ => up i a l) le_rfl s List.suffix_rfl
        | .inr a, l, _ => up i a l) _)
    · exact fun i j => fun | .inl s => hF.ex (loop b) i j s | .inr a => hF i j a
    · exact fun | .inl s => iInf_le _ | .inr a => hg a

private theorem wp_le_of_tries [Nonempty (Try 𝒪)] {E : Fn S}
    (call : ∀ h q g x, (∀ μ, Patches 𝒪 h q μ → ∑' a, μ a * g a ≤ x) → E q g ≤ p q + x) {t : Alg S α} {f T}
    (h : ∀ O ∈ 𝒪, ∀ n, ∑' x, t.run O n [] 0 x * x.cost p τ f ≤ T) : t.wp E τ f ≤ T := by
  refine (wp_le_iSup_ex call t [] (F := fun _ a _ => f a) (fun _ _ _ _ _ _ => le_rfl) fun _ _ => by simp).trans
    (iSup_le fun i => le_trans (le_of_eq ?_) (h _ i.2.2 i.1))
  simpa [Run.cost] using (expectation_eq i.2.1 i.1 t [] 0 fun a _ => f a).symm

/-- The bound `wp` is approached by oracles with history. -/
theorem wp_le_of_run (ne : ∀ q, (L q).Nonempty) {t : Alg S α} {f T}
    (h : ∀ O : S.Oracle, (∀ k q, O k q ∈ L q) → ∀ n, ∑' x, t.run O n [] 0 x * x.cost p τ f ≤ T) :
    t.wp (L.fn p) τ f ≤ T := by
  have some (k : History S) (q) : (ne q).some ∈ L q := (ne q).some_mem
  have : Nonempty (Try {O | ∀ k q, O k q ∈ L q}) := ⟨0, _, some⟩
  exact wp_le_of_tries (fun k q _ _ le => Laws.fn_le fun μ hμ => le μ (patches_of_mem some k q hμ)) h

/-- A lower bound for what each call of `O` yields gives one for the executions with `O`. -/
theorem wp_le_run {O : S.Oracle} {E : Fn S} (hE : ∀ k q g, E q g ≤ p q + ∑' a, O k q a * g a) (t : Alg S α) (f) :
    t.wp E τ f ≤ ⨆ n, ∑' x, t.run O n [] 0 x * x.cost p τ f := by
  have patches (k q) : Patches {O} k q (O k q) := fun c => ⟨O, rfl, rfl, fun a l _ => congrFun (c a).2.2 l⟩
  exact wp_le_of_tries (𝒪 := {O}) (fun k q g _ le => (hE k q g).trans (add_le_add_right (le _ (patches k q)) _))
    (by rintro _ rfl n; exact le_iSup_of_le n le_rfl)

/-- The converse of `Alg.out_of_run`. -/
theorem sure_of_run {ans : AllowedAnswers S} (ne : ∀ q, (Laws.on ans q).Nonempty) {t : Alg S α} {P : α → Prop}
    (h : ∀ O : S.Oracle, (∀ k q, O k q ∈ Laws.on ans q) → ∀ n x a, t.run O n [] 0 x ≠ 0 → x.out = some a → P a) :
    t.Sure ans P := sure_iff_wp.2 <| wp_le_of_run (T := 0) ne fun O hO n => (ENNReal.tsum_eq_zero.2 fun x => by
    by_cases hx : t.run O n [] 0 x = 0
    · simp [hx]
    · cases e : x.out <;> simp [Run.cost, e, h O hO n x _ hx]).le

end QL.Alg
