/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Adjoint.Chains.Query
public import QLStatement.P01.Text.Five.Sharp
import QL.P01.Adjoint.Chains.ParamsTime
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.P01.Adjoint.Poly.Params
import QL.P01.Adjoint.Decomposition.PairPolyRing
import QL.Data.Sizes.Rules
import QL.Num.Logs.Basic
public import QL.P01.Adjoint.Chains.Chain
import QL.P01.Adjoint.Chains.Params
import QL.P01.Adjoint.Decomposition.Split

/-! # Repeated executions; generators of the groups `O(L; 𝔮)`: the proof of Theorem 31.4 (end of Section 36.2) -/

public section

namespace QL.Pair

open Matrix Alg

/-! ## Repetition of a circuit that succeeds with probability `3/4` -/

/-- PAPER. Proofs of Theorem 31.4 and of Theorem 31.2 (a): the number of executions. -/
theorem repeats_eq {ε : ℚ} (h : SmallEps ε) : repeats ε = ⌈1 / 2 * Real.logb 2 (1 / ε)⌉₊ := by
  have h0 : (0 : ℝ) < ε := by exact_mod_cast h.1
  refine eq_of_forall_ge_iff fun k => ?_
  rw [repeats, Nat.clog_le_iff_le_pow (by norm_num), Nat.ceil_le, Nat.ceil_le, one_div_mul_eq_div,
    div_le_iff₀ (c := 2) two_pos, Real.logb_le_iff_le_rpow one_lt_two (by positivity), ← Rat.cast_le (K := ℝ), mul_comm,
    Real.rpow_mul_natCast zero_le_two]
  norm_num

theorem quarter_pow_repeats_le {ε : ℚ} (h : 0 < ε) : ENNReal.ofReal (1 / 4 : ℚ) ^ repeats ε ≤ .ofReal ε := by
  rw [← ENNReal.ofReal_pow (by norm_num), ← Rat.cast_pow, div_pow, one_pow]
  refine ENNReal.ofReal_le_ofReal (Rat.cast_le.2 ((one_div_le (by positivity) h).2 ?_))
  exact_mod_cast Nat.ceil_le.1 (Nat.le_pow_clog (b := 4) (by norm_num) _)

derive_poly unary repeats

section Repeat

variable {S : Interface} {α : Type} [Enc α] {line : List ℕ} {ε : ℚ} {merge : List α → List α → List α}
  {t : Alg S (List α)} {Ok Good : List α → Prop} {ans : AllowedAnswers S} {L : Laws S}

theorem sure_repeated (nil : Ok []) (ok : ∀ l a, Ok l → Ok a → Ok (merge l a)) (h : t.Sure ans Ok) :
    (repeated line ε merge t).Sure ans Ok :=
  .forEach (fun _ => Ok) nil fun _ _ _ l _ hl => h.bind fun a ha => .step (ok l a hl ha)

/-- The result is good as soon as one of the outputs is good. -/
theorem prob_repeated (nil : Ok []) (ok : ∀ l a, Ok l → Ok a → Ok (merge l a))
    (good : ∀ l a, Ok l → Ok a → Good l ∨ Good a → Good (merge l a)) (hL : ∀ q a, L.ans q a → ans q a)
    (h : t.Sure ans Ok) (pr : t.prob L (¬Good ·) ≤ .ofReal (1 / 4 : ℚ)) (hε : 0 < ε) :
    (repeated line ε merge t).prob L (¬Good ·) ≤ .ofReal ε := by
  replace h a (o : t.Out L.ans a) := h a (o.mono hL)
  refine (prob_forEach_le_pow (r := .ofReal (1 / 4 : ℚ)) (fun _ => Ok) _ nil ?_ fun _ _ _ l _ hl _ => ?_).trans ?_
  · rintro - - - l - hl _ ⟨a, ha, e⟩
    obtain rfl := out_step.1 e
    exact ⟨ok l a hl (h a ha), mt fun g => good l a hl (h a ha) (.inl g)⟩
  · exact (prob_mono (t := t) fun a ha => mt fun g => good l a hl (h a ha) (.inr g)).trans pr
  · rw [List.length_range]
    exact quarter_pow_repeats_le hε

theorem asks_repeated {ok : S.Query → Prop} (h : t.Asks ⊤ ok) : (repeated line ε merge t).Asks ⊤ ok :=
  .forEach (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial) fun _ _ _ _ _ _ => h.bind fun _ _ => .step

/-- The number of calls and rounds, if `t` makes one call. -/
theorem events_repeated (h : t.events L ≤ 1) : (repeated line ε merge t).events L ≤ 2 * repeats ε + 1 := by
  refine (wp_forEach_le (T := 1) (L.good_top 1) (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial)
    fun _ _ _ _ _ _ => (wp_bind ..).trans_le h).trans_eq ?_
  rw [List.length_range]; ring

section
variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {α : Γ.ι → Type} [∀ i, Enc (α i)]
  {ans : ∀ i, AllowedAnswers (S i)} {line : List ℕ} {ε : Γ.ι → ℚ} {t : ∀ i, Alg (S i) (List (α i))} (hε : Poly Γ ε)
  (ht : Feas Γ ans t)
include hε ht

/-- After `n` rounds the list that is kept has at most `w n` times the size of one output. -/
private theorem feas_repeated {merge : ∀ i, List (α i) → List (α i) → List (α i)} {w : ℕ → ℕ} (mono : Monotone w)
    (hw : PBd Γ fun i => w (repeats (ε i)))
    (hm : Poly (Γ.all fun i => List (α i) × List (α i)) fun p => merge p.1 p.2.1.1 p.2.1.2)
    (size : ∀ i l a n b, leafCount l ≤ 1 + w n * b → leafCount a ≤ b → leafCount (merge i l a) ≤ 1 + w (n + 1) * b) :
    Feas Γ ans fun i => repeated line (ε i) (merge i) (t i) := by
  obtain ⟨b, hb, le⟩ := ht.small
  let Inv i (done : List ℕ) (l : List (α i)) : Prop := leafCount l ≤ 1 + w done.length * b i
  have bound : PBd Γ fun i => 1 + w (repeats (ε i)) * b i := by poly
  refine .forEach Inv (fun _ => le_add_right le_rfl) ?step (.of_le bound ?small) (repeats.polyU hε).list_range .nil
    (.bind ht.weaken (.step _ ?merge))
  case step =>
    rintro i u - - l - hl _ ⟨a, ha, e⟩
    obtain rfl := out_step.1 e
    simpa [Inv] using size i l a _ _ hl (le i a ha)
  case small =>
    rintro i l ⟨u, v, e, hl⟩
    have : u.length ≤ repeats (ε i) := by simpa using (congrArg List.length e).ge.trans' (by simp)
    exact hl.trans (by gcongr; exact mono this)
  case merge =>
    poly

theorem feas_union : Feas Γ ans fun i => repeated line (ε i) (· ++ ·) (t i) :=
  feas_repeated hε ht monotone_id (repeats.polyU hε).bd (by poly) fun _ l a n b hl ha => by
    have := leafCount_append l a
    rw [id, add_mul] at *
    omega

theorem feas_longest : Feas Γ ans fun i => repeated line (ε i) longer (t i) :=
  feas_repeated hε ht (w := fun _ => 1) monotone_const (.const 1) (by poly [longer]) fun _ l a _ _ hl ha => by
      unfold longer
      split <;> omega

end

/-! ### The union of lists of elements of a group -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem AllIn.append {l l' : List (Matrix ι ι ℚ)} {H : Set (GL ι ℚ)} (h : AllIn l H) (h' : AllIn l' H) :
    AllIn (l ++ l') H := List.forall_mem_append.2 ⟨h, h'⟩

/-- A list of elements of a group generates it if a part of the list does. -/
theorem Generates.mono {l l' : List (Matrix ι ι ℚ)} {H : Subgroup (GL ι ℚ)}
    (h : Generates l (H : Set _)) (sub : l ⊆ l') (h' : AllIn l' (H : Set _)) : Generates l' (H : Set _) :=
  Set.Subset.antisymm ((Subgroup.closure_le H).2 fun _ hg => have ⟨_, hx, e⟩ := h' _ hg; Units.ext e ▸ hx)
    (h.ge.trans (Subgroup.closure_mono fun _ hg => sub hg))

variable [Enumeration ι] [Enc ι] {t : Alg S (List (Matrix ι ι ℚ))}

theorem sure_union {H : Set (GL ι ℚ)} (h : t.Sure ans (AllIn · H)) :
    (repeated line ε (· ++ ·) t).Sure ans (AllIn · H) :=
  sure_repeated (List.forall_mem_nil _) (fun _ _ => .append) h

theorem prob_union {H : Subgroup (GL ι ℚ)} (hL : ∀ q a, L.ans q a → ans q a) (h : t.Sure ans (AllIn · H))
    (pr : t.prob L (¬Generates · H) ≤ .ofReal (1 / 4 : ℚ)) (hε : 0 < ε) :
    (repeated line ε (· ++ ·) t).prob L (¬Generates · H) ≤ .ofReal ε := by
  refine prob_repeated (List.forall_mem_nil _) (fun _ _ => .append) (fun l a hl ha g => ?_) hL h pr hε
  obtain g | g := g
  · exact g.mono (List.subset_append_left ..) (hl.append ha)
  · exact g.mono (List.subset_append_right ..) (hl.append ha)

end Repeat

/-! ### A longest output of the decomposition circuit (the argument of Corollary 5.3, for pairs) -/

section
variable {ι : Type} [Fintype ι] {S : Matrix ι ι ℚ} {L N : Submodule ℤ (ι → ℚ)} {Ω : EndStr ι}

/-- A list with at least as many members as a complete one is complete. -/
theorem SplitOk.all_of_length_le [DecidableEq ι] (hP : IsPair S N L) {o o' : List (Submodule ℤ (ι → ℚ))}
    (h : SplitOk S L N Ω o) (h' : SplitOk S L N Ω o') (all : SplitAll S L N Ω o') (le : o'.length ≤ o.length) :
    SplitAll S L N Ω o := by
  obtain ⟨s, mem, orth, rfl⟩ := h
  obtain ⟨t, mem', -, rfl⟩ := h'
  rw [splitAll_iff hP fun p hp => (mem' p hp).1] at all
  exact (splitAll_iff hP fun p hp => (mem p hp).1).2
    ((idems_BBE hP).eq_atoms_of_length_le mem orth all (by simpa using le))

private theorem splitOk_longer (o a) (ho : SplitOk S L N Ω o) (ha : SplitOk S L N Ω a) :
    SplitOk S L N Ω (longer o a) := by
  unfold longer
  split <;> assumption

variable [Enc (Submodule ℤ (ι → ℚ))] {T : Interface} {t : Alg T (List (Submodule ℤ (ι → ℚ)))}
  {ans : AllowedAnswers T} {ε : ℚ} {line : List ℕ}

/-- The longest of several outputs. -/
theorem sure_longest (h : t.Sure ans (SplitOk S L N Ω)) : (repeated line ε longer t).Sure ans (SplitOk S L N Ω) :=
  sure_repeated ⟨[], nofun, .nil, rfl⟩ splitOk_longer h

/-- It is complete with probability at least `1 - ε`. -/
theorem prob_longest [DecidableEq ι] (hP : IsPair S N L) {𝓛 : Laws T} (h𝓛 : ∀ q a, 𝓛.ans q a → ans q a)
    (h : t.Sure ans (SplitOk S L N Ω)) (pr : t.prob 𝓛 (¬SplitAll S L N Ω ·) ≤ .ofReal (1 / 4 : ℚ)) (h0 : 0 < ε) :
    (repeated line ε longer t).prob 𝓛 (¬SplitAll S L N Ω ·) ≤ .ofReal ε := by
  refine prob_repeated ⟨[], nofun, .nil, rfl⟩ splitOk_longer (fun o a ho ha g => ?_) h𝓛 h pr h0
  have le : o.length ≤ (longer o a).length ∧ a.length ≤ (longer o a).length := by
    unfold longer
    split <;> omega
  obtain g | g := g
  · exact (splitOk_longer o a ho ha).all_of_length_le hP ho g le.1
  · exact (splitOk_longer o a ho ha).all_of_length_le hP ha g le.2

end

/-! ## Generators of the groups `O(L; 𝔮)`: the proof of Theorem 31.4 (end of Section 36.2) -/

open Adjoint
open scoped Pointwise

/-- `j₀ = ⌈lg f'⌉` -/
@[expose] noncomputable def GroupQuery.steps (q : GroupQuery) : ℕ := Nat.clog 2 (nilIndex q.ring q.q)

/-- The input of the circuit, for the chain of powers of `𝔮`. -/
@[expose] noncomputable def GroupQuery.toGen (q : GroupQuery) : GenQuery q.r (Fin q.r) :=
  q.input q.ring q.steps ((List.range (q.steps + 1)).map (powChain q.ring q.q))

variable {q : GroupQuery}

section
variable {r : ℕ} {S : Matrix (Fin r) (Fin r) ℚ} {v : Fin r → Fin r → ℚ}

theorem gsNormSq_pos (hS : S.PosDef) (hv : LinearIndependent ℚ v) (hr : 1 ≤ r) : 0 < gsNormSq S v := by
  refine lt_of_lt_of_le ?_ (le_gsNormSq ⟨0, hr⟩)
  exact quad_gs_eq hS.isSymm v _ ▸ gsSq_pos (hS.isInner.posDef hv) _

/-- Vectors and a form of at most `β` bits. -/
private theorem gsNormSq_le (hS : S.PosDef) {β : ℕ} (h : leafCount S ≤ β) (h' : leafCount v ≤ β) (hr : r ≤ β) :
    gsNormSq S v ≤ 2 ^ (5 * β) :=
  have height := (((Ht.of_leafCount S).mono h).gram ((Ht.of_leafCount (of v)).mono h')).mono
    (by simp; omega : _ ≤ 5 * β)
  gsNormSq_le_iff.2 ⟨by positivity, fun i => (quad_gs_le hS v i).trans (height.quad_le i)⟩

end

namespace GroupQuery

private theorem term_toGen {j : ℕ} (hj : j ≤ q.steps) : q.toGen.term j = powChain q.ring q.q j := by
  simp [GenQuery.term, toGen, input, Nat.lt_succ_of_le hj]

private theorem Valid.one_le (h : q.Valid) : 1 ≤ q.r := Fin.pos_iff_nonempty.2 h.pair.pos

/-- By 35.3 (d), `2^j₀ < 2 f' ≤ 2 (r + 1) ≤ 4 r²`. -/
private theorem Valid.params (h : q.Valid) :
    Params q.r (Module.finrank ℤ q.ring) (.replicate q.steps (Module.finrank ℤ q.ring)) (gsNormSq q.S q.v) q.RSq := by
  obtain ⟨f, hf⟩ := h.nil
  have hr := h.one_le
  have hD := IsPair.finrank_rr h.pair (Ω := Pair.endStr q.Ω)
  refine ⟨hr, hD.1, hD.2.trans_eq (by simp), ?_, fun x hx => (List.eq_of_mem_replicate hx).symm ▸ ⟨hD.1, le_rfl⟩,
    gsNormSq_pos h.pair.posDef h.frame.indep hr, le_max_left ..⟩
  have index_le : nilIndex q.ring q.q ≤ q.r + 1 := by simpa using (hf.card_succ h.pair).nilIndex.2
  rw [List.length_replicate]
  refine le_of_lt ?_
  calc 2 ^ q.steps < 2 * nilIndex q.ring q.q := by
        have := hf.nilIndex.1.one_le
        logs [steps]
    _ ≤ 2 * (q.r + 1) := Nat.mul_le_mul_left 2 index_le
    _ ≤ 4 * q.r ^ 2 := by nlinarith

end GroupQuery

/-- Proof of Theorem 31.4: the hypotheses of Theorem 36.3 hold for the chain of powers, with `μ_j = D`. -/
theorem GroupQuery.Valid.toGen (h : q.Valid) : q.toGen.Valid := by
  obtain ⟨f, hf⟩ := h.nil
  have hc : IsChain q.ring (powChain q.ring q.q) q.steps := hf.isChain_powers h.pair
  have fg := IsPair.fg_rr h.pair (Ω := Pair.endStr q.Ω)
  have hl : q.toGen.μ.length = q.steps := List.length_replicate
  have h0 := h.params.R₁_pos
  exact
    { params := h.params
      pair := h.pair
      endStr := h.endStr
      rank := rfl
      length := by simp [GroupQuery.toGen, GroupQuery.input]
      chain := hl ▸ hc.congr fun _ => term_toGen
      dim j hj := by
        rw [hl] at hj
        rw [term_toGen hj, term_toGen hj.le]
        simpa [GroupQuery.toGen, GroupQuery.input, hj] using hc.dimTwo_le_finrank fg hj
      index := by
        rw [term_toGen (Nat.zero_le _), hf.powChain_zero]
        exact relIndex_eq_two_pow fg hf.two_le
      frame := h.frame
      frame' := { h.frame' with
        short i := (h.frame'.short i).trans (mod_cast (le_div_iff₀' h0).2 (le_max_right ..)) }
      basis := h.basis
      basis' := h.basis' }

theorem GroupQuery.Valid.group_toGen (h : q.Valid) : q.toGen.group = OrthQ q.S q.L (Pair.endStr q.Ω) q.q := by
  obtain ⟨f, hf⟩ := h.nil
  rw [GenQuery.group_eq, term_toGen (Nat.zero_le _), hf.powChain_zero]
  rfl

/-- One round of the recursion gives the next term. -/
private theorem GroupQuery.Valid.next_power (h : q.Valid) (n : ℕ) :
    let l := (List.range (n + 1)).map (powChain q.ring q.q)
    l.getLastD q.q = powChain q.ring q.q n ∧
      l ++ [l.getLastD q.q * l.getLastD q.q ⊔ (2 : ℤ) • q.ring] =
        (List.range (n + 1 + 1)).map (powChain q.ring q.q) := by
  obtain ⟨f, hf⟩ := h.nil
  have last : ((List.range (n + 1)).map (powChain q.ring q.q)).getLastD q.q = powChain q.ring q.q n := by
    simp [List.range_succ]
  refine ⟨last, ?_⟩
  rw [last, List.range_succ (n := n + 1), List.map_append, List.map_singleton, hf.powChain_succ (rr_mul_rr h.pair.le)]

private theorem GroupQuery.Valid.first_power (h : q.Valid) : [q.q] = (List.range (0 + 1)).map (powChain q.ring q.q) :=
  h.nil.elim fun _ hf => by simp [hf.powChain_zero]

private theorem GroupQuery.Valid.sure_powers (h : q.Valid) {S : Interface} {ans : AllowedAnswers S} (n : ℕ) :
    (q.powers q.ring n).Sure ans (· = (List.range (n + 1)).map (powChain q.ring q.q)) :=
  (Sure.forEach (fun u l => l = (List.range (u.length + 1)).map (powChain q.ring q.q)) h.first_power
    fun u _ _ _ _ e => .step (by simpa [e] using (h.next_power u.length).2)).mono fun _ e => by simpa using e

theorem implements_groups : groupsTask.Implements genTask.ans genTask.laws groups := by
  have sure {q : GroupQuery} (h : q.Valid) := Task.sure_ask (T := genTask) (q := q.toGen.call (.fin q.r)) h.toGen
  refine ⟨fun q h =>
    .step_bind (.step_bind ((h.sure_powers _).bind fun _ e => e ▸ .step_bind (sure_union (h.group_toGen ▸ sure h)))),
    fun q h => ?_⟩
  obtain ⟨f, hf⟩ := h.nil
  have e : q.toGen.group = orthQ h.pair _ hf.mul_le := h.group_toGen
  refine prob_bind_le_of_forall (t := q.powers q.ring q.steps) fun _ o => h.sure_powers _ _ o ▸ ?_
  exact prob_union (H := orthQ h.pair _ hf.mul_le) (fun _ _ => Task.ans_of_laws) (e ▸ sure h)
    (e ▸ genTask.prob_ask (q := q.toGen.call (.fin q.r)) h.toGen) h.eps.1

private theorem asks_powers {S : Interface} {ok : S.Query → Prop} (n : ℕ) : (q.powers q.ring n).Asks ⊤ ok :=
  .forEach (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial) fun _ _ _ _ _ _ => .step

theorem asks_groups (h : q.Valid) : (groups q).Asks ⊤ (· = q.toGen.call (.fin q.r)) :=
  .step_bind (.step_bind ((asks_powers _).bind fun _ o => h.sure_powers _ _ o ▸ .step_bind (asks_repeated (.ask rfl))))

theorem events_groups (q : GroupQuery) (L : Laws genSig) :
    (groups q).events L ≤ 2 * repeats q.ε + 1 + (1 + q.steps) := by
  have powers : (q.powers q.ring q.steps).events L ≤ 1 + q.steps :=
    (wp_forEach_le (T := 0) (L.good_top 1) (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial)
      fun _ _ _ _ _ _ => le_rfl).trans_eq (by simp)
  exact (wp_le_add (g := 0) (L.good_top 1) fun _ _ => (events_repeated (events_ask ..)).trans le_self_add).trans
    (add_le_add_right powers _)

/-- The ring `𝔯`, the least `f'` with `𝔮^f' ⊆ 2𝔯`, `R₁²` and `R²`; the size of the circuit depends on them. -/
noncomputable abbrev GroupQuery.prepared (q : GroupQuery) :
    Submodule ℤ (Matrix (Fin q.r) (Fin q.r) ℚ) × UnaryNumber × ℚ × ℚ :=
  (q.ring, ⟨nilIndex q.ring q.q⟩, gsNormSq q.S q.v, q.RSq)

section
variable {Γ : Ctx} {q : Γ.ι → GroupQuery} (hq : Poly Γ q) (valid : ∀ i, (q i).Valid)
include hq valid

private theorem poly_ring :
    (Poly Γ fun i => (0 : Matrix (Fin (q i).r) (Fin (q i).r) ℚ)) ∧ (Poly Γ fun i => (q i).ring) ∧
    Small Γ (fun i => Submodule ℤ (Matrix (Fin (q i).r) (Fin (q i).r) ℚ))
      fun i X => (2 : ℤ) • (q i).ring ≤ X ∧ X ≤ (q i).ring :=
  have pair i := (valid i).pair
  have h0 : Poly Γ fun i => (0 : Matrix (Fin (q i).r) (Fin (q i).r) ℚ) :=
    poly_zero_like (S := fun i => (q i).S) (by poly)
  ⟨h0, by poly,
    small_between_rr (L := fun i => (q i).L) (N := fun i => (q i).N) h0 (by poly) (by poly) (GroupQuery.poly_Ω hq)
      (pair · |>.latL) (pair · |>.latN)⟩

private theorem un_index (hr : Poly Γ fun i => (q i).ring) : PolyU Γ fun i => nilIndex (q i).ring (q i).q := by
  obtain ⟨h0, -, small⟩ := poly_ring hq valid
  have pair i := (valid i).pair
  exact un_nilIndex h0 hr small (GroupQuery.poly_q hq) (n := fun i => (q i).r + 1) (by poly) (pair · |>.fg_rr)
    (fun i => rr_mul_rr (pair i).le) fun i => (valid i).nil.elim fun _ h => by simpa using h.card_succ (pair i)

theorem GroupQuery.poly_prepared : Poly Γ fun i => (q i).prepared := by
  obtain ⟨-, hr, -⟩ := poly_ring hq valid
  have pair i := (valid i).pair
  have left : Poly Γ fun i => gsNormSq (q i).S (q i).v := poly_gsNormSq (by poly) (by poly) (pair · |>.posDef)
  have right : Poly Γ fun i => gsNormSq (q i).S (q i).v' := poly_gsNormSq (by poly) (by poly) (pair · |>.posDef)
  exact hr.mk ((un_index hq valid hr).mk (left.mk ((Poly.const 1).rat_max (left.rat_mul right))))

/-- The number `𝖲` is computed from them. -/
theorem GroupQuery.poly_sz (known : Poly Γ fun i => (q i).prepared) : Poly Γ fun i => (q i).toGen.sz := by
  have pair i := (valid i).pair
  have hr := known.fst
  have rank : PolyU Γ fun i => (q i).r := by poly
  have hD : PolyU Γ fun i => Module.finrank ℤ (q i).ring :=
    .of_le (by poly) (rank.un_pow 2) fun i => (pair i).finrank_rr.2.trans_eq (by simp)
  have hμ := ((Poly.const 2).un_clog (PolyU.toPoly known.snd.fst)).list_replicate hD.toPoly
  exact sz.poly rank hD hμ known.snd.snd.snd

section
variable (hr : Poly Γ fun i => (q i).ring)
include hr

private theorem feas_powers {S : Interface} [InterfaceCode S] {ans : AllowedAnswers S}
    (hj : PolyU Γ fun i => (q i).steps) :
    Feas Γ (fun _ => ans) fun i => (q i).powers (q i).ring (q i).steps := by
  obtain ⟨h0, -, small⟩ := poly_ring hq valid
  have fg i : (q i).ring.FG := (valid i).pair.fg_rr
  have below i j := (valid i).nil.elim fun _ nil => nil.powChain_le j
  have two := poly_two_smul h0 hr small fg
  refine .forEach (fun i u l => l = (List.range (u.length + 1)).map (powChain (q i).ring (q i).q))
    (valid · |>.first_power) (fun i u _ _ _ _ e => .step (by simpa [e] using ((valid i).next_power u.length).2))
    ((small.list hj.un_succ.bd).mono ?_) hj.list_range (by poly) (.step _ ?_)
  · rintro i _ ⟨u, v, e, rfl⟩
    have : u.length ≤ (q i).steps := by simpa using (congrArg List.length e).ge.trans' (by simp)
    exact ⟨by simpa, List.forall_mem_map.2 fun j _ => ⟨le_sup_right, below i j⟩⟩
  · have last := Poly.var.snd.list_getLastD (GroupQuery.poly_q hq).weaken (Γ := Γ.ext (fun i => ℕ × List _)
      fun i p => ∃ u v, List.range (q i).steps = u ++ p.1 :: v ∧
        p.2 = (List.range (u.length + 1)).map (powChain (q i).ring (q i).q))
    refine Poly.var.snd.list_append (.cons (poly_mul_sup h0 two fg last last ?_ ?_) .nil)
    all_goals
      intro p
      obtain ⟨u, -, -, e⟩ := p.2.2
      exact (fg _).of_le ((e ▸ ((valid p.1).next_power u.length).1).trans_le (below _ _))

private theorem poly_input {chain : ∀ i, List (Submodule ℤ (Matrix (Fin (q i).r) (Fin (q i).r) ℚ))} (hc : Poly Γ chain)
    (hj : PolyU Γ fun i => (q i).steps) (radii : Poly Γ fun i => (gsNormSq (q i).S (q i).v, (q i).RSq))
    (ok : ∀ i, ((q i).input (q i).ring (q i).steps (chain i)).Valid) :
    Poly Γ fun i => (q i).input (q i).ring (q i).steps (chain i) := by
  obtain ⟨h0, -, small⟩ := poly_ring hq valid
  have pair i := (valid i).pair
  have fg i : (q i).ring.FG := (pair i).fg_rr
  have fg' i : (q i).q.FG := (valid i).nil.elim fun _ h => (fg i).of_le h.le
  refine GenQuery.poly_of_valid ok ?_ ?_ (un_dimTwo h0 hr (GroupQuery.poly_q hq) fg fg') ?_ radii.fst radii.snd
    ?_ ?_ ?_ ?_ hc ?_ ?_ ?_ ?_ small <;> poly [GroupQuery.input]

/-- The lines after the first two, which read `𝔯` and `j₀`. -/
private theorem feas_chain (c : ℕ) (hj : PolyU Γ fun i => (q i).steps)
    (radii : Poly Γ fun i => (gsNormSq (q i).S (q i).v, (q i).RSq)) :
    Feas Γ (fun _ => genTask.small c) fun i => ((q i).powers (q i).ring (q i).steps).bind fun chain =>
      (Alg.step [31, 4, 3] ((q i).input (q i).ring (q i).steps chain)).bind fun x =>
        repeated (α := Matrix (Fin (q i).r) (Fin (q i).r) ℚ) [31, 4, 4] (q i).ε (· ++ ·)
          (ask (S := genSig) (x.call (.fin (q i).r))) := by
  refine (feas_powers hq valid hr hj).bind ?_
  have ok (p : (Γ.ext _ fun i => ((q i).powers (q i).ring (q i).steps).Out (genTask.small c)).ι) :
      ((q p.1).input (q p.1).ring (q p.1).steps p.2.1).Valid := (valid p.1).sure_powers _ _ p.2.2 ▸ (valid p.1).toGen
  exact (Feas.step _ (poly_input hq.weaken (valid ·.1) hr.weaken .var hj.weaken radii.weaken ok)).bind
    (feas_union (by poly) (Task.feas_ask Poly.var fun p => out_step.1 p.2.2 ▸ ok p.1))

end

theorem feas_groups (known : Poly Γ fun i => (q i).prepared) (c : ℕ) :
    Feas Γ (fun _ => genTask.small c) fun i => groups (q i) :=
  .step_share known.fst fun ring => .step_share known.snd.fst.weaken fun index =>
    feas_chain hq.weaken.weaken (valid ·.1.1) ring.weaken c ((Poly.const 2).un_clog (PolyU.toPoly index))
      known.snd.snd.weaken.weaken

end

/-- Proof of Theorem 31.4: `λ ≤ poly(β)`. -/
private theorem GroupQuery.Valid.lam_le (h : q.Valid) {β : ℕ} (hβ : 2 ≤ β) (bits : leafCount q ≤ β) :
    lam q.r q.RSq ≤ β ^ 4 := by
  obtain ⟨hr, hS, hv, hv'⟩ : q.r ≤ β ∧ leafCount q.S ≤ β ∧ leafCount q.v ≤ β ∧ leafCount q.v' ≤ β :=
    ⟨by size, by size, by size, by size⟩
  have radius : q.RSq ≤ 2 ^ (5 * β) * 2 ^ (5 * β) := max_le (by bound) <| mul_le_mul
    (gsNormSq_le h.pair.posDef hS hv hr) (gsNormSq_le h.pair.posDef hS hv' hr) gsNormSq_nonneg (by positivity)
  have rank : (q.r : ℚ) ≤ 2 ^ β := mod_cast hr.trans Nat.lt_two_pow_self.le
  calc _ ≤ 6 * β + 2 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (Nat.ceil_le.2 (by logs [h.params.one_le_R]))
    _ ≤ _ := by nlinarith [Nat.pow_le_pow_left hβ 3]

/-- Proof of Theorem 31.4: the bound for the size of the circuit, from 36.2 (b), for every `f` with `𝔮^f ⊆ 2𝔯`. -/
theorem GroupQuery.Valid.sz_le (h : q.Valid) {f β C : ℕ} (hf : IsNil q.ring q.q f) (hβ : 2 ≤ β) (bits : leafCount q ≤ β)
    (hC : 2 ^ 11 ≤ C) : (q.toGen.sz : ℝ) ≤ groupsSteps C q.r (Module.finrank ℤ q.ring) f q.R β := by
  have hp := h.params
  have steps_lt : (q.steps : ℝ) < Real.logb 2 f + 1 :=
    (Nat.cast_le.2 (Nat.clog_mono_right 2 hf.nilIndex.2)).trans_lt ((Real.clog_bounds 2 f).2)
  have dd_le : dd q.r q.RSq ≤ ⌈C * Real.logb 2 (4 * q.r * q.R) ^ 2⌉₊ :=
    Nat.cast_le.1 (((dd_le_logb h.one_le hp.one_le_R).trans
      (mul_le_mul_of_nonneg_right (mod_cast hC) (sq_nonneg _))).trans (Nat.le_ceil _))
  have nine_le := nine_le_dd h.one_le hp.one_le_R
  set D := Module.finrank ℤ q.ring
  set w := ww q.r D (.replicate q.steps D) q.RSq with hw
  have product : ((List.replicate q.steps D).map (· + dd q.r q.RSq)).prod = w ^ q.steps := by
    rw [hw, ww, List.map_replicate, List.prod_replicate, List.length_replicate]
    split <;> simp [*]
  have w_le : w ≤ if f = 1 then D + 1 else D + ⌈C * Real.logb 2 (4 * q.r * q.R) ^ 2⌉₊ := by
    have : f = 1 → q.steps = 0 := fun e => Nat.clog_of_right_le_one (e ▸ hf.nilIndex.2) 2
    rw [hw, ww, List.length_replicate]
    split_ifs <;> omega
  have one_le_w : (1 : ℝ) ≤ w := mod_cast le_add_self.trans hp.succ_le_ww
  have one_le_R : 1 ≤ q.R := Real.one_le_sqrt.2 (mod_cast hp.one_le_R)
  have exponent : Real.logb 2 q.R + 12 + q.steps ≤ Real.logb 2 (q.R * f) + C := by logs [hf.one_le]
  have factor : lam q.r q.RSq ^ 12 ≤ β ^ C :=
    calc _ ≤ (β ^ 4) ^ 12 := by grw [h.lam_le hβ bits]
      _ ≤ _ := by logs
  calc (q.toGen.sz : ℝ) ≤ (lam q.r q.RSq : ℝ) ^ 12 * (w : ℝ) ^ (Real.logb 2 q.R + 12) * (w ^ q.steps : ℕ) :=
        product ▸ hp.bounds.2
    _ = (w : ℝ) ^ (Real.logb 2 q.R + 12 + q.steps) * (lam q.r q.RSq ^ 12 : ℕ) := by
        rw [Real.rpow_add_natCast (by positivity), Nat.cast_pow, Nat.cast_pow]
        ring
    _ ≤ (w : ℝ) ^ (Real.logb 2 (q.R * f) + C) * (β ^ C : ℕ) := by grw [exponent, factor]
    _ ≤ _ := by
        rw [groupsSteps, Nat.cast_pow]
        have : 0 ≤ Real.logb 2 (q.R * f) := by logs [hf.one_le]
        gcongr

/-- The bound of Theorem 31.4 grows with its arguments, and it absorbs powers of `β`. -/
theorem groupsSteps_mul_pow_le {C C' r r' D D' f β β' c e : ℕ} {R R' : ℝ} (hC : C ≤ C') (hc : c * C + e ≤ C')
    (h1 : 1 ≤ r) (hr : r ≤ r') (hD : D ≤ D') (hf : 1 ≤ f) (hR1 : 1 ≤ R) (hR : R ≤ R') (hβ1 : 1 ≤ β) (hβ : β' ≤ β ^ c) :
    groupsSteps C r D f R β' * β ^ e ≤ groupsSteps C' r' D' f R' β := by
  have w : ⌈C * Real.logb 2 (4 * r * R) ^ 2⌉₊ ≤ ⌈C' * Real.logb 2 (4 * r' * R') ^ 2⌉₊ := Nat.ceil_mono (by logs)
  have base {a b : ℕ} (h : a ≤ b) (h0 : b = 0 → f ≠ 1) :
      (a : ℝ) ^ (Real.logb 2 (R * f) + C) ≤ (b : ℝ) ^ (Real.logb 2 (R' * f) + C') := by
    refine (Real.rpow_le_rpow a.cast_nonneg (Nat.cast_le.2 h) (by logs)).trans ?_
    rcases b.eq_zero_or_pos with rfl | hb
    · have : 2 ≤ f := hf.lt_of_ne' (h0 rfl)
      rw [Nat.cast_zero, Real.zero_rpow (ne_of_gt (by logs))]
      positivity
    · exact Real.rpow_le_rpow_of_exponent_le (mod_cast hb) (by logs)
  rw [groupsSteps, groupsSteps, mul_assoc]
  exact mul_le_mul (base (by split <;> omega) (by split <;> omega)) (by logs) (by positivity) (by positivity)

theorem groupsSteps_mono {C C' r r' D D' f β β' : ℕ} {R R' : ℝ} (hC : C ≤ C') (h1 : 1 ≤ r) (hr : r ≤ r') (hD : D ≤ D')
    (hf : 1 ≤ f) (hR1 : 1 ≤ R) (hR : R ≤ R') (hβ1 : 1 ≤ β') (hβ : β ≤ β') :
    groupsSteps C r D f R β ≤ groupsSteps C' r' D' f R' β' := by
  simpa using groupsSteps_mul_pow_le (c := 1) (e := 0) hC (by omega) h1 hr hD hf hR1 hR hβ1 (by simpa using hβ)

end QL.Pair
