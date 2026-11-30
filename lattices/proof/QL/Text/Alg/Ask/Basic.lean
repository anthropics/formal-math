/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Ask.Clip
public import QL.Text.Alg.Law.NearLaws
public import QL.Text.Alg.Loops.Repeat
import QL.Text.Alg.Law.Weights

/-! # Texts with coins and one oracle

`Ask I O` has coins and an oracle whose answer to `x : I` is `some y`, `y : O x`, or `none`. An answer is read only up
to `bd x` (in `leafCount`): a longer one counts as `none`. -/

public section

open scoped ENNReal
open Real

namespace QL.Common

open Alg

variable {I : Type} {O : I → Type}

@[instance_reducible] instance [Enc I] [∀ x, Enc (O x)] : InterfaceCode (Ask I O) :=
  @instInterfaceCodeAdd coinSig (askSig I O) _ _

variable [∀ x, Enc (O x)]

/-- Answers of size at most `bd x`. -/
@[expose] def shortAns (bd : I → ℕ) : AllowedAnswers (askSig I O) :=
  fun x o => ∀ y ∈ o, leafCount y ≤ bd x

/-- Any bits; answers of size at most `bd x`. -/
@[expose] def askAns (bd : I → ℕ) : AllowedAnswers (Ask I O) :=
  AllowedAnswers.add (S := coinSig) (S' := askSig I O) ⊤ (shortAns bd)

/-- Fair bits; the laws of `L`, read up to `bd`. -/
@[expose] noncomputable def askLaws (bd : I → ℕ) (L : OracleClass I O) : Laws (Ask I O) :=
  Laws.add (S := coinSig) (S' := askSig I O) .fair fun x => (·.map (clip (bd x))) '' L x

/-- A query costs one, coins nothing. -/
@[expose] def queryPrice : (Ask I O).Query → ℝ≥0∞ := Sum.elim 0 1

variable {A : Search I O} {bd : I → ℕ} {x : I} {p : ℝ}

theorem askLaws_spec_inr (𝒪 : RandomFunction I O) (x : I) : askLaws bd 𝒪.spec (.inr x) = {𝒪.clip bd x} :=
  Set.image_singleton

theorem askLaws_spec_eq_add (𝒪 : RandomFunction I O) :
    askLaws bd 𝒪.spec = Laws.add (S := coinSig) (S' := askSig I O) .fair (𝒪.clip bd).spec :=
  funext fun | .inl _ => rfl | .inr x => askLaws_spec_inr 𝒪 x

theorem askLaws_mono {L L' : OracleClass I O} (h : ∀ x, L x ⊆ L' x) (q) : askLaws bd L q ⊆ askLaws bd L' q :=
  match q with | .inl _ => subset_rfl | .inr x => Set.image_mono (h x)

omit [∀ x, Enc (O x)] in
theorem RandomFunction.Solves.spec_subset {𝒪 : RandomFunction I O} (h : 𝒪.Solves A p) (x : I) :
    𝒪.spec x ⊆ A.spec p x := by
  rintro _ rfl; exact h x

theorem askAns_of_laws {L : OracleClass I O} : ∀ q a, (askLaws bd L).ans q a → askAns bd q a
  | .inl _, _, _ => trivial
  | .inr _, _, ⟨_, ⟨_, _, rfl⟩, h⟩ => fun y hy => by
    obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    simpa using (Option.filter_eq_some_iff.1 hy).2

instance {L : OracleClass I O} : (askLaws bd L).Within (askAns bd) := ⟨askAns_of_laws⟩

theorem good_askLaws (L : OracleClass I O) (p) : ((askLaws bd L).fn p).Good (askAns bd) := Laws.Within.good p

/-- Any bits; answers of size at most `bd x` that are solutions if `x` is an instance. -/
@[expose] def Search.fitAns (B : Search I O) (bd : I → ℕ) : AllowedAnswers (Ask I O) :=
  AllowedAnswers.add (S := coinSig) (S' := askSig I O) ⊤ fun x o => shortAns bd x o ∧
    (B.IsInstance x → ∃ y ∈ o, B.IsSolution x y)

theorem Search.ans_of_laws {B : Search I O} {x : I} (h : B.IsInstance x → ∀ y, B.IsSolution x y → leafCount y ≤ bd x) :
    ∀ o, (askLaws bd (B.spec 1)).ans (.inr x) o → B.fitAns bd (.inr x) o := by
  refine fun o ho => ⟨askAns_of_laws _ _ ho, fun inst => ?_⟩
  obtain ⟨_, ⟨μ, hμ, rfl⟩, ho⟩ := ho
  obtain ⟨o, possible, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
  obtain ⟨y, rfl, sol⟩ := PMF.mem_of_one_le_pr (hμ inst) possible
  exact ⟨y, by simp [clip, h inst y sol], sol⟩

/-! ## Tossing and asking -/

section
variable {γ : Type} {L : OracleClass I O} {𝒪 : RandomFunction I O}

theorem askLaws_ans_inr {o} : (askLaws bd L).ans (.inr x) o ↔ ∃ μ ∈ L x, ∃ o', μ o' ≠ 0 ∧ clip (bd x) o' = o :=
  ⟨fun ⟨_, ⟨μ, h, rfl⟩, e⟩ => ⟨μ, h, (PMF.mem_support_map_iff ..).1 e⟩,
    fun ⟨μ, h, e⟩ => ⟨_, ⟨μ, h, rfl⟩, (PMF.mem_support_map_iff ..).2 e⟩⟩

private theorem nonempty_askLaws (h : ∀ x, (L x).Nonempty) : ∀ q, (askLaws bd L q).Nonempty
  | .inl _ => ⟨_, rfl⟩
  | .inr x => (h x).image _

theorem RandomFunction.nonempty_spec (𝒪 : RandomFunction I O) : ∀ q, (askLaws bd 𝒪.spec q).Nonempty :=
  nonempty_askLaws fun _ => ⟨_, rfl⟩

/-- A stateless oracle gives one law for each query. -/
theorem askLaws_spec (𝒪 : RandomFunction I O) :
    askLaws bd 𝒪.spec = .one (S := Ask I O) (Sum.rec (fun n => .uniformOfFintype (Fin n → Bool)) (𝒪.clip bd)) :=
  funext fun | .inl _ => rfl | .inr x => askLaws_spec_inr 𝒪 x

theorem dist_toss (n : ℕ) : (toss n).Dist (askLaws bd L) (.uniformOfFintype (Fin n → Bool)) := .ask rfl

theorem dist_query (x : I) : (query x).Dist (askLaws bd 𝒪.spec) (𝒪.clip bd x) := .ask (askLaws_spec_inr 𝒪 x)

/-- An oracle for `A` fails with probability at most `1 - p`, if solutions are short enough to be read. -/
theorem prob_query_le (i : A.IsInstance x) (small : ∀ y, A.IsSolution x y → leafCount y ≤ bd x) :
    ((query x).prob (askLaws bd (A.spec p)) fun o => ¬∃ y ∈ o, A.IsSolution x y) ≤ .ofReal (1 - p) := by
  refine prob_ask_le (S := Ask I O) ?_
  rintro _ ⟨μ, hμ, rfl⟩
  exact (PMF.pr_compl _ {o : Option (O x) | ∃ y ∈ o, A.IsSolution x y}).trans_le
    (sub_le_sub_left ((hμ i).trans_eq (prob_map_clip μ small).symm) 1)

omit [∀ x, Enc (O x)] in
theorem asks_toss {ans : AllowedAnswers (Ask I O)} {ok : I → Prop} (n : ℕ) : (toss n).Asks ans (Sum.elim ⊤ ok) :=
  .ask trivial

/-- A text that ends after boundedly many events has a law, for every stateless oracle. -/
theorem exists_dist_ask {t : Alg (Ask I O) γ} {E : ℕ} (h : t.events (.on (askAns bd)) ≤ E) (𝒪 : RandomFunction I O) :
    ∃ μ, t.Dist (askLaws bd 𝒪.spec) μ := by
  have rounds : t.wp ((askLaws bd 𝒪.spec).fn 0) 1 0 ≤ E :=
    (wp_mono_laws (fun _ => le_rfl) zero_le le_rfl).trans ((events_mono askAns_of_laws).trans h)
  rw [askLaws_spec] at *
  exact exists_dist (ne_top_of_le_ne_top (ENNReal.natCast_ne_top E) rounds)

end

/-! ## Oracles with near laws -/

variable {γ : Type} {t : Alg (Ask I O) γ} {L L' : OracleClass I O} {e : ℝ} {Q : ℕ}

private theorem near_ask
    (h : ∀ x, t.Asked (askLaws bd L).ans (.inr x) → ∀ μ ∈ L x, ∃ ν ∈ L' x, μ.totalVariation ν ≤ e) :
    t.NearLaws (askLaws bd L) (askLaws bd L') (Sum.elim 0 fun _ => e) := by
  rintro (n | x) o
  · exact fun μ hμ => ⟨μ, hμ, by simp⟩
  · rintro _ ⟨μ, hμ, rfl⟩
    obtain ⟨ν, hν, le⟩ := h x o μ hμ
    exact ⟨_, ⟨ν, hν, rfl⟩, (PMF.tv_map_le ..).trans le⟩

theorem tv_le_of_near {μ ν : PMF γ} (he : 0 ≤ e)
    (h : ∀ x, t.Asked (askLaws bd L).ans (.inr x) → ∀ μ ∈ L x, ∃ ν ∈ L' x, μ.totalVariation ν ≤ e)
    (hQ : t.wp ((askLaws bd L).fn queryPrice) 0 0 ≤ Q) (hμ : t.Dist (askLaws bd L) μ) (hν : t.Dist (askLaws bd L') ν) :
    μ.totalVariation ν ≤ Q * e := by
  refine (near_ask h).tv_le hμ hν (by positivity)
    ((wp_price_le_mul (c := .ofReal e) (p := queryPrice) (τ := 0) zero_le ?_).trans ?_)
  · rintro (_ | _) - <;> simp [queryPrice]
  · grw [hQ, ENNReal.ofReal_mul Q.cast_nonneg, ENNReal.ofReal_natCast, mul_comm]

end QL.Common
