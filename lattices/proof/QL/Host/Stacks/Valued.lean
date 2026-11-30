/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Runs.Priced
import Crypto.Machine.Paths
import Crypto.Words.Memory
public import QL.Host.Stacks.Basic
public import QL.Host.Device.Plain
import QL.Host.Device.Formats
import QL.Comb.List.Count

/-! # The trusted notions of time and chance from valuations of runs -/

public section

open scoped ENNReal

/-! ## The words that a run has written are not more than its steps and its space -/

namespace Crypto.Prog

open ITree Crypto.Comp

variable {Ω Ξ : Type} (ℓ : ℕ)

/-- The words from `ℓ` on that are not zero; infinite if the input does not end before `ℓ`. -/
private noncomputable def cnt (C : Store) : ℕ∞ :=
  {a | ℓ ≤ a ∧ C.mem a ≠ 0}.encard + ⨆ _ : ¬∀ a, ℓ ≤ a → C.input a = 0, ⊤

private theorem cnt_write (C : Store) (v : ℕ) (ws : List Word) : cnt ℓ (C.write v ws) ≤ cnt ℓ C + ws.length := by
  have written : (Set.Ico v (v + ws.length)).encard = ws.length := by
    rw [← Finset.coe_Ico, Set.encard_coe_eq_coe_finsetCard]
    simp
  have sub : {a | ℓ ≤ a ∧ (C.write v ws).mem a ≠ 0} ⊆ {a | ℓ ≤ a ∧ C.mem a ≠ 0} ∪ Set.Ico v (v + ws.length) := by
    intro a ha
    by_cases inside : a ∈ Set.Ico v (v + ws.length)
    · exact .inr inside
    · exact .inl ⟨ha.1, writeAt_outside C.mem v ws (i := a) (by simp at inside; omega) ▸ ha.2⟩
  rw [cnt, cnt, add_right_comm, ← written]
  exact add_le_add_left ((Set.encard_le_encard sub).trans (Set.encard_union_le ..)) _

private theorem gauge_cnt : Gauge (cnt ℓ) 1 where
  atom u C := by
    cases u <;> try exact le_self_add
    simpa [Atom.act, Atom.cost] using (cnt_write ..).trans (by simp)
  write C v ws := by simpa using cnt_write ℓ C v ws
  bit _ _ _ := le_self_add
  guest C v n lv := by
    refine le_trans (cnt_write ℓ ⟨fun _ => 0, writeAt (fun _ => 0) 1 [lv], fun _ => 0, fun _ => 0⟩ 0
      (readWords C.mem v n)) ?_
    simp [cnt]

variable {Θ : QSig Ω Ξ}

private theorem cnt_start (ps : List ℕ) (input : List Word) : cnt input.length (.start ps input) = 0 := by
  have beyond (a) (h : input.length ≤ a) : (Store.start ps input).input a = 0 :=
    writeAt_outside (fun _ => 0) 0 input (by omega)
  have none : {a | input.length ≤ a ∧ (Store.start ps input).mem a ≠ 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun a h => h.2 (beyond a h.1)
  rw [cnt, iSup_neg (not_not.2 beyond), none]
  simp

variable {P : Prog Ω Ξ} {w pc f : ℕ} {ps : List ℕ} {input : List Word} {es : Trace Θ} {l : Store × Cost}

private theorem cnt_le_steps (p : (P.tree Θ w pc (.start ps input) f).Path es l) :
    cnt input.length l.1 ≤ l.2.steps := by
  simpa [Control.pot_root, cnt_start] using (gauge_cnt input.length).path_tree (by simp [cnt]) p

/-- Words beyond the input that are not zero count for the space. -/
private theorem card_le_fp {D : Store} {n : ℕ} {A : Finset ℕ} (input : ∀ a, n ≤ a → D.input a = 0)
    (hA : ∀ a, a ∈ A ↔ n ≤ a ∧ D.mem a ≠ 0) : A.card ≤ D.fp := by
  have fin : {a | D.mem a ≠ D.input a}.Finite := (A ∪ .range n).finite_toSet.subset fun a ha => by
    rcases lt_or_ge a n with lt | ge
    · simp [lt]
    · exact Finset.mem_union_left _ ((hA a).2 ⟨ge, input a ge ▸ ha⟩)
  rw [Store.fp, add_assoc, ← Set.ncard_coe_finset]
  exact le_add_right (Set.ncard_le_ncard (fun a ha e => ((hA a).1 ha).2 (e.trans (input a ((hA a).1 ha).1))) fin)

/-- At the end of a run the words that are not zero are few. -/
theorem exists_cells (p : (P.tree Θ w pc (.start ps input) f).Path es l) :
    ∃ A : Finset ℕ, (∀ a, l.1.mem a ≠ 0 → a ∈ A) ∧ A.card ≤ min l.2.steps l.2.space + input.length := by
  have count := cnt_le_steps p
  have beyond : ∀ a, input.length ≤ a → l.1.input a = 0 := by
    by_contra e
    rw [cnt, iSup_pos e] at count
    simp at count
  replace count : {a | input.length ≤ a ∧ l.1.mem a ≠ 0}.encard ≤ l.2.steps := le_self_add.trans count
  have fin := Set.finite_of_encard_le_coe count
  have steps : fin.toFinset.card ≤ l.2.steps := by
    rw [fin.encard_eq_coe_toFinset_card] at count
    exact_mod_cast count
  have space : fin.toFinset.card ≤ l.2.space :=
    (card_le_fp beyond fun _ => fin.mem_toFinset).trans (fp_le_of_path_tree p).2
  refine ⟨fin.toFinset ∪ .range input.length, fun a ha => Finset.mem_union.2 ?_,
    (Finset.card_union_le ..).trans (Nat.add_le_add (le_min steps space) (by simp))⟩
  exact (le_or_gt ..).imp (fun h => fin.mem_toFinset.2 ⟨h, ha⟩) Finset.mem_range.2

end Crypto.Prog

namespace QL

open Crypto Crypto.Comp ITree Filter Topology Tape

variable {α β : Type} [Enc α] [Enc β]

section
variable {A : CoinProgram} {x : α} {good : β → Prop} {told : List ℕ}

/-- CONSISTENCY of `chance`: it is the probability under a fresh uniform word at each toss. -/
theorem ofReal_chance : .ofReal (chance A x good told) =
    ⨆ N, fairCoin.prob (m := N) A told N (wordsOf x) fun r => ∃ y, good y ∧ Says r.out y :=
  ofReal_iSup_coinProb fun _ r _ _ => ∃ y, good y ∧ Says r y

theorem chance_nonneg (A : CoinProgram) (x : α) (good : β → Prop) : 0 ≤ chance A x good told :=
  Real.iSup_nonneg fun _ => PMF.pr_nonneg ..

end

namespace Tape

/-- The widths of the coin. -/
abbrev coinQ : QSig (Adjoin Empty) Empty := Arity.empty.withCoin.qsig

/-- The computation of `P` on `x` on fuel `N`. -/
noncomputable abbrev treeOn {Ω : Type} (Θ : QSig Ω Empty) (P : Prog Ω Empty) (x : α) (N : ℕ)
    (told : List ℕ := [(wordsOf x).length]) : Comp Θ (Prog.Store × Cost) := P.tree Θ 0 0 (.start told (wordsOf x)) N

/-- The value of `f` at the object that is written, after a one, at the beginning of `l`; infinite if there is none. -/
@[expose] noncomputable def said (f : β → ℝ≥0∞) (l : List Bool) : ℝ≥0∞ := ⨅ (y) (_ : true :: bitsOf y <+: l), f y

theorem said_le {f : β → ℝ≥0∞} {l y} (h : true :: bitsOf y <+: l) : said f l ≤ f y := iInf₂_le y h

/-- Zero on `good`, else infinite. -/
@[expose] noncomputable def gate (good : β → Prop) (y : β) : ℝ≥0∞ := ⨅ _ : good y, 0

omit [Enc β] in
private theorem of_gate_lt {good : β → Prop} {y : β} {c : ℝ≥0∞} (h : gate good y < c) : good y := (iInf_lt_iff.1 h).1

/-- Fair coins. -/
@[expose] noncomputable def fair : FnT (effSig coinQ) Unit :=
  lin (fun _ _ _ => PMF.uniformOfFintype _) fun _ _ _ _ => ()

theorem good_fair : fair.Good ⊤ := good_lin

/-! ## What the memory shows -/

section
variable {mem : ℕ → Crypto.Word} {a m : ℕ} {l l' : List Bool} {y y' : β}

theorem Shows.prefix (h : Shows mem a l) (e : l' <+: l) : Shows mem a l' := fun j hj => by
  obtain ⟨u, rfl⟩ := e
  rw [h j (by simp; omega)]
  simp [List.getElem?_append_left hj]

/-- What follows `k` words lies `k` words further on. -/
theorem Shows.drop (h : Shows mem a l) (k : ℕ) : Shows mem (a + k) (l.drop (64 * k)) := fun j hj => by
  have bit := h (64 * k + j) (by simp at hj; omega)
  rw [Nat.mul_add_div (by decide), Nat.mul_add_mod] at bit
  simpa [add_assoc] using bit

theorem says_iff_shows : Says (readBits mem a m) y ↔ bitSize y < m ∧ Shows mem a (true :: bitsOf y) := by
  refine ⟨fun h => ?_, fun ⟨short, shows⟩ => List.prefix_iff_getElem.2 ⟨by simpa using short, fun j hj => ?_⟩⟩
  · have short : bitSize y < m := by simpa using h.length_le
    refine ⟨short, fun j hj => ?_⟩
    rw [List.getD_eq_getElem _ _ hj, h.getElem hj, List.getElem_ofFn, getLsbD_readBits]
    exact (Nat.le_of_lt_succ hj).trans_lt short
  · rw [List.getElem_ofFn, shows.getLsbD_eq ((Nat.le_of_lt_succ hj).trans_lt short) hj, List.getD_eq_getElem _ _ hj]

theorem shows_of_says (h : Says (readBits mem a m) y) : Shows mem a (true :: bitsOf y) := (says_iff_shows.1 h).2

theorem Shows.says (h : Shows mem a (true :: bitsOf y)) (short : bitSize y < m) : Says (readBits mem a m) y :=
  says_iff_shows.2 ⟨short, h⟩

theorem exists_shows {f : β → ℝ≥0∞} {c : ℝ≥0∞} (h : ⨅ (o) (_ : Shows mem a o), said f o < c) :
    ∃ y, Shows mem a (true :: bitsOf y) ∧ f y < c := by
  simp only [said, iInf_lt_iff] at h
  obtain ⟨o, shows, y, start, lt⟩ := h
  exact ⟨y, shows.prefix start, lt⟩

theorem Shows.prefix_unpack {n : ℕ} (h : Shows mem a l) (le : l.length ≤ 64 * n) :
    l <+: unpack (readWords mem a n) := by
  refine List.prefix_iff_getElem.2 ⟨by simpa using le, fun i hi => ?_⟩
  rw [← List.getD_eq_getElem _ false hi, ← List.getD_eq_getElem _ false, getD_unpack_readWords (hi.trans_le le), h i hi]

private theorem count_true_eq (l : List Bool) :
    l.count true = ((Finset.range l.length).filter fun j => l.getD j false = true).card := by
  rw [List.count_eq_countP, List.countP_eq_card]
  exact congrArg _ (Finset.filter_congr fun j hj => by simp [Finset.mem_range.1 hj])

/-- The ones that the memory shows lie in words that are not zero. -/
theorem Shows.count_le (h : Shows mem a l) {A : Finset ℕ} (hA : ∀ a, mem a ≠ 0 → a ∈ A) :
    l.count true ≤ 64 * A.card := by
  rw [count_true_eq, mul_comm, ← Finset.card_range 64, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun j => (a + j / 64, j % 64)) (fun j hj => ?_) fun i _ j _ e => ?_
  · obtain ⟨inside, one⟩ := Finset.mem_filter.1 hj
    refine Finset.mem_product.2 ⟨hA _ fun zero => ?_, Finset.mem_range.2 (Nat.mod_lt _ (by decide))⟩
    rw [← h j (Finset.mem_range.1 inside), zero] at one
    simp at one
  · simp only [Prod.mk.injEq] at e
    omega

variable [Enc.Injective β]

theorem Shows.unique (h : Shows mem a (true :: bitsOf y)) (h' : Shows mem a (true :: bitsOf y')) : y = y' :=
  (h.says (m := bitSize y + bitSize y' + 1) (by omega)).unique (h'.says (by omega))

/-- The value at what the memory shows. -/
theorem Shows.le_said (h : Shows mem a (true :: bitsOf y)) (f : β → ℝ≥0∞) :
    f y ≤ ⨅ (o) (_ : Shows mem a o), said f o :=
  le_iInf₂ fun _ shows => le_iInf₂ fun _ start => h.unique (shows.prefix start) ▸ le_rfl

end

section
open QL.BinaryTree

theorem length_prefixCode_tag (n : ℕ) : (ofUnary n).prefixCode.length = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ofUnary_succ, prefixCode, ih]; omega

end

/-! ## From valuations of runs to the trusted notions -/

/-- The number of words of an input has few words. -/
theorem _root_.QL.wt_length_wordsOf_le (x : α) : Prog.wt (wordsOf x).length ≤ bitSize x + 1 :=
  (Prog.wt_le_succ _).trans (Nat.succ_le_succ (length_wordsOf_le_bitSize x))

variable {x : α} {M T k : ℕ} {B : ℝ≥0∞} {ok : β → Prop}

section
variable {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {P : Prog Ω Empty} {p : ℕ}

omit [DecidableEq Ω] in
/-- After more than `T` transitions all runs have ended within the bounds. -/
theorem Priced.all_tree {ps input F N} {M : ℕ∞} (hp : ∀ o, ar.price o ≤ p)
    (h : Priced P ps input M (worst ar.qsig) 1 F () T) (late : T < N) :
    (P.tree ar.qsig 0 0 (.start ps input) N).All fun es l =>
      l.2.steps + Trace.weight (Eff.charge ar.prices) es ≤ (p + 1) * T ∧ l.2.space ≤ M ∧
        ⨅ (o) (_ : Shows l.1.mem (l.1.aregs 0) o), F o () < (T + 1 : ℕ) := by
  have all := all_ptree (Θ := ar.qsig) (w := 0) (.root P 0 id 0 (.start ps input)) N
  simp only [Prog.tree, tree_eq_ptree, all_bind]
  refine all.of_path fun es ⟨o, κ⟩ path => ?_
  have below : (T : ℝ≥0∞) < (T + 1 : ℕ) := by exact_mod_cast T.lt_succ_self
  obtain ⟨fits, lt⟩ := pay_lt ((h.pay_le path).trans_lt below)
  have steps : κ.steps ≤ T := Nat.le_of_lt_succ (by exact_mod_cast (one_mul _).ge.trans_lt (le_self_add.trans_lt lt))
  obtain _ | D := o
  · exact absurd (all.path path rfl) (by dsimp only; omega)
  have calls := ((weight_le_steps hp _ _).path path).trans (Nat.mul_le_mul_left p steps)
  refine .done ⟨?_, fits, le_add_self.trans_lt lt⟩
  rw [List.append_nil, Nat.add_mul]
  dsimp only
  omega

/-- The worst case; `k` steps pay for the length that the program is told. -/
theorem Priced.timeWith (hP : P.Classical) (hp : ∀ o, ar.price o ≤ p) (told : Prog.wt (wordsOf x).length ≤ k)
    (h : Priced P [(wordsOf x).length] (wordsOf x) M (worst ar.qsig) 1 (fun l _ => said (gate ok) l) () T) :
    TimeWithOracles ar P x (P.length + k + (p + 1) * T : ℕ) (space := (P.length + M : ℕ)) ok := by
  have ended := h.all_tree hp T.lt_succ_self
  have spelt : ∀ᶠ N in atTop, (treeOn ar.qsig P x (T + 1)).All fun _ l => ∃ y, ok y ∧ Says (l.1.result N) y :=
    All.eventually <| ended.mono fun _ l h => have ⟨y, shows, allowed⟩ := exists_shows h.2.2
      (eventually_gt_atTop (bitSize y)).mono fun N hN => ⟨y, of_gate_lt allowed, shows.says hN⟩
  obtain ⟨N, spelt, le, time⟩ :=
    (spelt.and ((eventually_ge_atTop (T + 1)).and (eventually_ge_atTop (P.length + k + (p + 1) * T)))).exists
  refine ⟨hP, N, forall_runsWith_iff (Φ := fun r k s => (k : ℝ) ≤ _ ∧ (s : ℝ) ≤ _ ∧ ∃ y, ok y ∧ Says r y).2 ?_⟩
  rw [Prog.tree_eq_of_total ended.total le]
  exact (ended.and spelt).mono fun _ _ ⟨⟨cost, space, _⟩, out⟩ =>
    have whole : P.length + Prog.wt (wordsOf x).length + _ + _ ≤ P.length + k + (p + 1) * T := by omega
    ⟨whole.trans time, Nat.cast_le.2 whole, Nat.cast_le.2 (Nat.add_le_add_left (Nat.cast_le.1 space) _), out⟩

end

variable {P : CoinProgram}

theorem coin_price : ∀ o, Arity.empty.withCoin.price o ≤ 1 := fun | none => le_rfl

/-- The log of the coins does not matter for a function of the result. -/
private theorem val_logged_fairCoin {γ : Type} (t : Comp coinQ γ) (f : γ → ℝ≥0∞) (z) :
    val (logged fairCoin) t (fun a _ => f a) z = val fair t (fun a _ => f a) () := by
  induction t generalizing z with
  | done => rfl
  | ask e q k ih =>
    simp only [logged] at ih
    cases e
    case call o =>
      obtain _ | ⟨⟨⟩⟩ := o
      simp only [val, fair, logged, lin, ih]
      rfl
    all_goals simp only [val, fair, logged, lin]

/-- Without qubits the coins alone are random. -/
theorem worth_fairCoin {γ : Type} {t : Comp coinQ γ} (ht : t.Classical) (f : γ → ℝ≥0∞) :
    worth fairCoin t (fun a _ => f a) [] (Quantum.Ket.zero 0) = val fair t (fun a _ => f a) () :=
  (worth_eq_val_logged ht ..).trans (val_logged_fairCoin ..)

theorem Priced.fair_to_drawn {ps input} {M : ℕ∞} {τ F} (h : Priced P ps input M fair τ F () B)
    (hP : P.Classical) : Priced P ps input M (drawn fairCoin) τ (fun l _ => F l ()) (Seen.start _ 0) B :=
  Priced.to_drawn (F := fun l _ => F l ()) hP fun n => (val_logged_fairCoin _ (pay M τ F · ()) _).trans_le (h n)

end Tape

end QL
