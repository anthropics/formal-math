/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Circuits.Space
public import QLStatement.P01.Circuits.Reuse
public import QL.Ket.Method.Rotate
import QL.Quantum.Built.OneCircuit.Written
import Batteries.Data.BitVec.Lemmas

/-! # A circuit of space `s` on `s` qubits that are measured, reset and used again (after Definition 32.1) -/

public section

namespace QL.Common.QuantumCircuit

open Crypto Matrix Ket

/-! ## Places for the qubits -/

variable {ι : Type} [DecidableEq ι] {s : ℕ}

/-- The members of `A` have distinct places below `s`. -/
private structure Seated (s : ℕ) (place : ι → ℕ) (A : Finset ι) : Prop where
  lt : ∀ w ∈ A, place w < s
  inj : ∀ v ∈ A, ∀ w ∈ A, place v = place w → v = w

omit [DecidableEq ι] in
private theorem Seated.mono {place : ι → ℕ} {A B : Finset ι} (h : Seated s place A) (sub : B ⊆ A) : Seated s place B :=
  ⟨fun w hw => h.lt w (sub hw), fun v hv w hw => h.inj v (sub hv) w (sub hw)⟩

private theorem exists_seated_extend {A : Finset ι} (few : A.card ≤ s) (N : Finset ι) :
    ∀ f : ι → ℕ, Seated s f (A \ N) → ∃ g : ι → ℕ, (∀ w ∉ N, g w = f w) ∧ Seated s g A := by
  induction N using Finset.induction_on with
  | empty => exact fun f h => ⟨f, fun _ _ => rfl, by simpa using h⟩
  | insert a N ha ih =>
    intro f h
    by_cases mem : a ∈ A
    · have fewer : (A \ insert a N).card < A.card :=
        Finset.card_lt_card ⟨Finset.sdiff_subset, fun sub => by simpa using sub mem⟩
      obtain ⟨k, hk, free⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := (A \ insert a N).image f)
        (t := .range s) (Finset.card_image_le.trans_lt (fewer.trans_le (few.trans_eq (Finset.card_range s).symm)))
      obtain ⟨g, same, seated⟩ := ih (Function.update f a k)
        ⟨by have := h.lt; grind [Function.update_apply], by have := h.inj; grind [Function.update_apply]⟩
      exact ⟨g, by grind [Function.update_apply], seated⟩
    · obtain ⟨g, same, seated⟩ := ih f (h.mono fun x hx => by grind)
      exact ⟨g, by grind, seated⟩

/-- Intervals are colored with as many colors as meet at one time. -/
private theorem exists_place {A : ℕ → Finset ι} (convex : ∀ a b c w, a ≤ b → b ≤ c → w ∈ A a → w ∈ A c → w ∈ A b)
    (few : ∀ t, (A t).card ≤ s) : ∀ n, ∃ f : ι → ℕ, ∀ t < n, Seated s f (A t)
  | 0 => ⟨0, nofun⟩
  | n + 1 => by
    obtain ⟨f, hf⟩ := exists_place convex few n
    have old {x} (hx : x ∈ A n \ (A n \ (Finset.range n).biUnion A)) : 0 < n ∧ x ∈ A (n - 1) := by
      obtain ⟨now, a, ha, before⟩ : x ∈ A n ∧ ∃ a < n, x ∈ A a := by simpa +contextual using hx
      exact ⟨by omega, convex a _ n x (by omega) (by omega) before now⟩
    obtain ⟨g, same, seated⟩ := exists_seated_extend (few n) (A n \ (Finset.range n).biUnion A) f
      ⟨fun x hx => (hf _ (Nat.sub_one_lt (old hx).1.ne')).lt x (old hx).2,
        fun x hx y hy => (hf _ (Nat.sub_one_lt (old hx).1.ne')).inj x (old hx).2 y (old hy).2⟩
    refine ⟨g, fun t ht => ?_⟩
    obtain ht | rfl := Nat.lt_succ_iff_lt_or_eq.1 ht
    · have kept w (hw : w ∈ A t) : g w = f w := same w (by simpa using fun _ => ⟨t, ht, hw⟩)
      exact ⟨fun w hw => kept w hw ▸ (hf t ht).lt w hw,
        fun v hv w hw => kept v hv ▸ kept w hw ▸ (hf t ht).inj v hv w hw⟩
    · exact seated

/-! ## Circuits with resets -/

variable {G κ : Type} [Gates G] {n s : ℕ}

private theorem getLsbD_put (q : Fin n) (b : Bool) (z : BitVec n) (k : ℕ) :
    (put q b z).getLsbD k = if k = q then b else z.getLsbD k := by
  by_cases lt : k < n
  · simp [put, lt, Function.update_apply, Fin.ext_iff]
  · simp [show k ≠ q by omega, BitVec.getLsbD_of_ge _ _ (not_lt.1 lt)]

private theorem op_mulVec [Gates.Matrices G] (g : Placed n G) (ψ : BitVec n → ℂ) (z : BitVec n) :
    (g.operator *ᵥ ψ) z = ∑ v, Gates.Matrices.mat g.gate (pick g.qubit z) v * ψ (setBits g.qubit v z) :=
  onQubits_mulVec_apply g.distinct ..

private theorem chance_measure [Gates.Matrices G] (q : Fin n) (l : List (Move n G)) (ψ T) :
    chance (.inl (.inr q) :: l) ψ T = ∑ b, chance l (sift (·[q]) b ψ) fun o => T (b :: o) := rfl

/-- Without resets this is the probability of Definition A.8. -/
private theorem chance_steps [Gates.Matrices G] (D : List (Placed n G ⊕ Fin n)) (ψ : BitVec n → ℂ)
    (S : Set (BitVec n)) :
    chance (D.map .inl) ψ (fun _ => S) = ((branches D ψ).map (weight · S)).sum := by
  induction D generalizing ψ with
  | nil => simp [chance, branches, weight]
  | cons step D ih =>
    obtain g | q := step
    · exact ih _
    · simp [chance_measure, branches, ih, add_comm]
      rfl

/-- A qubit on which no operation acts may be measured first. -/
private theorem sum_chance_sift [Gates.Matrices G] {D : List (Placed n G ⊕ Fin n)} {w : Fin n}
    (idle : ¬Touches D w) (ψ T) :
    ∑ b, chance (D.map .inl) (sift (·[w]) b ψ) T = chance (D.map .inl) ψ T := by
  induction D generalizing ψ T with
  | nil =>
    simp only [List.map_nil, chance, sift]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => by by_cases bit : y[w] <;> simp [bit, -Fin.getElem_fin]
  | cons step D ih =>
    have later : ¬Touches D w := fun ⟨s, hs, h⟩ => idle ⟨s, .tail _ hs, h⟩
    obtain g | q := step
    · have off j : (g.qubit j : ℕ) ≠ w := fun e => idle ⟨_, .head _, j, Fin.ext e⟩
      have commute b : g.operator *ᵥ sift (·[w]) b ψ = sift (·[w]) b (g.operator *ᵥ ψ) := funext fun y => by
        simp only [op_mulVec, sift, Fin.getElem_fin, getElem_setBits_off _ _ _ _ off]
        split <;> simp
      simp only [List.map_cons, chance, commute, ih later]
    · have commute b b' : sift (·[q]) b' (sift (·[w]) b ψ) = sift (·[w]) b (sift (·[q]) b' ψ) := funext fun y => by
        simp only [sift]
        split <;> split <;> rfl
      simp only [List.map_cons, chance_measure, commute]
      rw [Finset.sum_comm]
      simp only [ih later]

/-! ## The live qubits at their places -/

section
variable [Gates.Matrices G] {place : Fin n → ℕ} {L L' : Finset (Fin n)} {d : Fin n → Bool} {out : κ → Fin n}
  {D : List (Placed n G ⊕ Fin n)} {l : List (Move s G)} {w : Fin n} {ψ : BitVec n → ℂ} {z : BitVec s}

variable (place L d) in
/-- The qubits of `L` are read at their places; the others hold `d`. -/
private def lift (z : BitVec s) : BitVec n := .ofFnLE fun w => if w ∈ L then z.getLsbD (place w) else d w

variable (place L) in
/-- The places that no qubit of `L` takes hold `0`. -/
private def Clean (z : BitVec s) : Prop := ∀ k, z.getLsbD k → ∃ w ∈ L, place w = k

open Classical in
variable (place L d) in
/-- The state on the places. -/
private noncomputable def pull (ψ : BitVec n → ℂ) (z : BitVec s) : ℂ :=
  if Clean place L z then ψ (lift place L d z) else 0

private theorem pull_clean (tidy : Clean place L z) : pull place L d ψ z = ψ (lift place L d z) := ite_eq_left tidy

private theorem pull_dirty (dirty : ¬Clean place L z) : pull place L d ψ z = 0 := ite_eq_right dirty

private theorem getElem_lift (w : Fin n) :
    (lift place L d z)[w.1] = if w ∈ L then z.getLsbD (place w) else d w := by simp [lift]

private theorem eq_of_lift_eq {z' : BitVec s} (tidy : Clean place L z) (tidy' : Clean place L z')
    (same : lift place L d z = lift place L d z') : z = z' := by
  have bit w (hw : w ∈ L) : z.getLsbD (place w) = z'.getLsbD (place w) := by
    simpa [getElem_lift, hw] using congrArg (·[w.1]) same
  refine BitVec.eq_of_getLsbD_eq fun k _ => Bool.eq_iff_iff.2 ⟨fun set => ?_, fun set => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := tidy k set
    exact bit w hw ▸ set
  · obtain ⟨w, hw, rfl⟩ := tidy' k set
    exact (bit w hw).trans set

private theorem pull_single (tidy : Clean place L z) :
    pull place L d (Pi.single (lift place L d z) 1) = Pi.single z 1 := funext fun z' => by
  obtain rfl | ne := eq_or_ne z' z
  · simp [pull_clean tidy]
  · by_cases tidy' : Clean place L z'
    · rw [pull_clean tidy', Pi.single_eq_of_ne (mt (eq_of_lift_eq tidy' tidy) ne), Pi.single_eq_of_ne ne]
    · rw [pull_dirty tidy', Pi.single_eq_of_ne ne]

variable (place out l D L) in
/-- The moves `l` do on the places of `L` what `D` does, if the other qubits have fixed values, which are `0` for those
that are still to be used. -/
private def Good : Prop :=
  ∀ (ψ : BitVec n → ℂ) (d : Fin n → Bool), (∀ y, ψ y ≠ 0 → ∀ w ∉ L, y[w.1] = d w) →
    (∀ w ∉ L, Touches D w ∨ w ∈ Set.range out → d w = false) → ∀ T,
      chance l (pull place L d ψ) (event (place ∘ out) T) = chance (D.map .inl) ψ (event (Fin.val ∘ out) T)

private theorem good_nil (seated : Seated s place L) (sub : ∀ k, out k ∈ L) :
    Good (s := s) (G := G) place L out [] [] := fun ψ d supp _ T => by
  classical
  have same_event (z : BitVec s) : z ∈ event (place ∘ out) T [] ↔ lift place L d z ∈ event (Fin.val ∘ out) T [] := by
    simp [event, getElem_lift, sub]
  have clean {z : BitVec s} (ne : ‖pull place L d ψ z‖ ^ 2 ≠ 0) : Clean place L z :=
    by_contra fun dirty => ne (by simp [pull_dirty dirty])
  simp only [List.map_nil, chance]
  refine Finset.sum_bij_ne_zero (fun z _ _ => lift place L d z) (fun z hz _ => by simpa [same_event] using hz)
    (fun z _ ne z' _ ne' => eq_of_lift_eq (clean ne) (clean ne')) (fun y hy ne => ?_)
    fun z _ ne => by rw [pull_clean (clean ne)]
  let z : BitVec s := .ofFnLE fun k => decide (∃ w ∈ L, place w = k ∧ y[w.1])
  have bit k : z.getLsbD k ↔ ∃ w ∈ L, place w = k ∧ y[w.1] := by
    have := seated.lt
    grind [BitVec.getLsbD_ofFnLE]
  have back : lift place L d z = y := BitVec.eq_of_getElem_eq fun w hw => by
    have := bit (place ⟨w, hw⟩)
    have := seated.inj
    have := supp y (by simpa using ne) ⟨w, hw⟩
    grind [getElem_lift ⟨w, hw⟩]
  have tidy : Clean place L z := fun k hk => ((bit k).1 hk).imp fun _ h => ⟨h.1, h.2.1⟩
  exact ⟨z, by simpa [same_event, back] using hy, by rwa [pull_clean tidy, back], back⟩

/-- Qubits that are still to be used take their places, which hold `0`. -/
private theorem Good.grow (h : Good place L' out D l) (seated : Seated s place L') (sub : L ⊆ L')
    (new : ∀ w ∈ L', w ∉ L → Touches D w ∨ w ∈ Set.range out) : Good place L out D l := fun ψ d supp zero T => by
  rw [← h ψ d (fun y hy w hw => supp y hy w (mt (@sub w) hw)) (fun w hw => zero w (mt (@sub w) hw)) T]
  congr 1
  funext z
  by_cases tidy : Clean place L z
  · have same : lift place L d z = lift place L' d z := BitVec.eq_of_getElem_eq fun w hw => by
      have := tidy (place ⟨w, hw⟩)
      have := seated.inj
      grind [getElem_lift ⟨w, hw⟩]
    rw [pull_clean tidy, pull_clean fun k hk => (tidy k hk).imp fun _ h => ⟨sub h.1, h.2⟩, same]
  · rw [pull_dirty tidy]
    refine by_contra fun ne => tidy fun k hk => ?_
    have tidy' : Clean place L' z := by_contra fun dirty => ne (pull_dirty dirty).symm
    obtain ⟨w, hw, rfl⟩ := tidy' k hk
    have := supp _ (pull_clean tidy' ▸ Ne.symm ne) w
    grind [getElem_lift w]

private theorem Good.gate {g : Placed n G} (h : Good place L out D l) (seated : Seated s place L)
    (sub : ∀ j, g.qubit j ∈ L) :
    ∃ g', stepAt Fin.val (.inl g') = stepAt place (.inl g) ∧ Good place L out (.inl g :: D) (.inl (.inl g') :: l) := by
  let g' : Placed s G := ⟨g.gate, fun j => ⟨_, seated.lt _ (sub j)⟩,
    fun i j e => g.distinct (seated.inj _ (sub i) _ (sub j) (congrArg Fin.val e))⟩
  refine ⟨g', rfl, fun ψ d supp zero T => ?_⟩
  have off {w} (hw : w ∉ L) j : (g.qubit j : ℕ) ≠ w := fun e => hw (Fin.ext e ▸ sub j)
  have read (z : BitVec s) : pick g'.qubit z = pick g.qubit (lift place L d z) := by
    ext j hj
    simp [getElem_pick', getElem_lift, sub, g', BitVec.getLsbD_eq_getElem (seated.lt _ (sub _))]
  have write v (z : BitVec s) : lift place L d (setBits g'.qubit v z) = setBits g.qubit v (lift place L d z) := by
    refine BitVec.eq_of_getElem_eq fun w hw => ?_
    by_cases used : ∃ j, g.qubit j = ⟨w, hw⟩
    · obtain ⟨j, e⟩ := used
      rw [getElem_setBits_at g.distinct _ _ j (congrArg _ e), getElem_lift ⟨w, hw⟩, ← e, ite_eq_left (sub j),
        BitVec.getLsbD_eq_getElem (seated.lt _ (sub j)), getElem_setBits_at g'.distinct _ _ j rfl]
    · rw [getElem_setBits_off _ _ _ _ fun j e => used ⟨j, Fin.ext e⟩, getElem_lift ⟨w, hw⟩, getElem_lift ⟨w, hw⟩]
      refine ite_congr rfl (fun mem => getLsbD_setBits_off _ _ _ fun j e => ?_) fun _ => rfl
      exact used ⟨j, seated.inj _ (sub j) _ mem e⟩
  have tidy v (z : BitVec s) : Clean place L (setBits g'.qubit v z) ↔ Clean place L z := forall_congr' fun k => by
    by_cases used : ∃ j, place (g.qubit j) = k
    · obtain ⟨j, rfl⟩ := used
      exact iff_of_true (fun _ => ⟨_, sub j, rfl⟩) fun _ => ⟨_, sub j, rfl⟩
    · rw [getLsbD_setBits_off _ _ _ fun j e => used ⟨j, e⟩]
  have commute : g'.operator *ᵥ pull place L d ψ = pull place L d (g.operator *ᵥ ψ) := funext fun z => by
    by_cases clean : Clean place L z
    · simp only [op_mulVec, pull_clean clean, pull_clean ((tidy _ z).2 clean), write, read]
      rfl
    · simp [op_mulVec, pull_dirty clean, pull_dirty (mt (tidy _ z).1 clean)]
  rw [chance, commute]
  refine h _ d (fun y hy w hw => ?_) (fun w hw use => zero w hw (use.imp_left fun ⟨s, hs, h⟩ => ⟨s, .tail _ hs, h⟩)) T
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((op_mulVec ..).symm.trans_ne hy)
  rw [← supp _ (right_ne_zero_of_mul hv) w hw, getElem_setBits_off _ _ _ _ (off hw)]

private theorem Good.measure (h : Good place L out D l) (seated : Seated s place L) (hw : w ∈ L) :
    Good place L out (.inr w :: D) (.inl (.inr ⟨_, seated.lt w hw⟩) :: l) := fun ψ d supp zero T => by
  rw [List.map_cons, chance_measure, chance_measure]
  refine Finset.sum_congr rfl fun b _ => ?_
  have commute : sift (fun z : BitVec s => z[(⟨_, seated.lt w hw⟩ : Fin s)]) b (pull place L d ψ) =
      pull place L d (sift (·[w]) b ψ) := funext fun z => by
    simp only [sift, pull, Fin.getElem_fin, getElem_lift, hw, ite_true, BitVec.getLsbD_eq_getElem (seated.lt w hw)]
    split <;> split <;> rfl
  rw [commute]
  exact h _ d (fun y hy => supp y fun e => hy (by simp [sift, e]))
    (fun w hw use => zero w hw (use.imp_left fun ⟨s, hs, h⟩ => ⟨s, .tail _ hs, h⟩)) fun o => T (b :: o)

/-- A qubit that is no longer in use is measured and reset. -/
private theorem Good.reset (h : Good place (L.erase w) out D l) (seated : Seated s place L) (hw : w ∈ L)
    (idle : ¬Touches D w) (inner : w ∉ Set.range out) : Good place L out D (.inr ⟨_, seated.lt w hw⟩ :: l) := by
  intro ψ d supp zero T
  rw [← sum_chance_sift idle]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← h (sift (·[w]) b ψ) (Function.update d w b)
    (fun y hy v hv => by have := supp y; grind [sift, Function.update_apply])
    (fun v hv use => by grind [Function.update_apply]) T]
  congr 1
  funext z
  have inj := seated.inj
  have same : lift place L d (put ⟨_, seated.lt w hw⟩ b z) = lift place (L.erase w) (Function.update d w b) z :=
    BitVec.eq_of_getElem_eq fun v hv => by grind [getElem_lift ⟨v, hv⟩, getLsbD_put, Function.update_apply]
  have tidy : Clean place (L.erase w) z ↔ ¬z.getLsbD (place w) ∧ Clean place L (put ⟨_, seated.lt w hw⟩ b z) := by
    simp only [Clean, getLsbD_put]
    refine ⟨fun clean => ⟨fun set => ?_, fun k hk => ?_⟩, fun ⟨unset, clean⟩ k hk => ?_⟩
    · grind [clean _ set]
    · split at hk
      exacts [⟨w, hw, Eq.symm ‹_›⟩, (clean k hk).imp fun _ h => ⟨Finset.mem_of_mem_erase h.1, h.2⟩]
    · have other : k ≠ place w := fun e => unset (e ▸ hk)
      obtain ⟨v, hv, rfl⟩ := clean k (by rwa [ite_eq_right other])
      exact ⟨v, Finset.mem_erase.2 ⟨fun e => other (e ▸ rfl), hv⟩, rfl⟩
  rw [Fin.getElem_fin, ← BitVec.getLsbD_eq_getElem (seated.lt w hw)]
  by_cases clean : Clean place (L.erase w) z
  · rw [ite_eq_right (tidy.1 clean).1, pull_clean (tidy.1 clean).2, pull_clean clean, same, sift,
      ite_eq_left (by simp [getElem_lift])]
  · rw [pull_dirty clean, ite_eq_left_iff]
    exact fun unset => pull_dirty fun clean' => clean (tidy.2 ⟨unset, clean'⟩)

private theorem Good.shrink (h : Good place L' out D l) (R : Finset (Fin n))
    (dead : ∀ w ∈ R, w ∉ L' ∧ ¬Touches D w ∧ w ∉ Set.range out) (seated : Seated s place (L' ∪ R)) :
    ∃ l' : List (Move s G), l'.filterMap Sum.getLeft? = l.filterMap Sum.getLeft? ∧ Good place (L' ∪ R) out D l' := by
  induction R using Finset.induction_on with
  | empty => exact ⟨l, rfl, by simpa using h⟩
  | insert a R ha ih =>
    obtain ⟨l', e, h'⟩ := ih (by grind) (seated.mono fun x hx => by grind)
    obtain ⟨new, idle, inner⟩ := dead a (by simp)
    have without : L' ∪ R = (L' ∪ insert a R).erase a := by grind
    exact ⟨.inr _ :: l', e, .reset (without ▸ h') seated (by simp) idle inner⟩

end

/-! ## The qubits in use -/

section
variable {C : QuantumCircuit G} {place : Fin (C.inputQubits + C.outputQubits + C.otherQubits) → ℕ}
  {out : κ → Fin (C.inputQubits + C.outputQubits + C.otherQubits)}

open Classical in
private noncomputable def live (C : QuantumCircuit G) (t : ℕ) :
    Finset (Fin (C.inputQubits + C.outputQubits + C.otherQubits)) := (C.inUse t).toFinset

private theorem mem_live {t q} : q ∈ C.live t ↔ q < C.inputQubits ∨ Touches (C.steps.take (t + 1)) q ∧
    (Touches (C.steps.drop t) q ∨ q < C.inputQubits + C.outputQubits) ∨ C.steps.length ≤ t ∧
      q < C.inputQubits + C.outputQubits := by
  classical exact Set.mem_toFinset

private theorem Touches.take {D : List (Placed n G ⊕ Fin n)} {a b q} (le : a ≤ b) :
    Touches (D.take a) q → Touches (D.take b) q := fun ⟨s, hs, h⟩ => ⟨s, List.take_subset_take_left _ le hs, h⟩

private theorem Touches.drop {D : List (Placed n G ⊕ Fin n)} {a b q} (le : a ≤ b) :
    Touches (D.drop b) q → Touches (D.drop a) q := fun ⟨s, hs, h⟩ => ⟨s, List.drop_subset_drop_left _ le hs, h⟩

/-- A qubit is in use during an interval of time. -/
private theorem SpaceAtMost.exists_seated (space : C.SpaceAtMost s) :
    ∃ place, ∀ t < C.steps.length + 1, Seated s place (C.live t) := by
  classical
  refine exists_place (fun a b c w le le' => ?_) (fun t => ?_) _
  · have := Touches.take (D := C.steps) (q := w) (Nat.succ_le_succ le)
    have := Touches.drop (D := C.steps) (q := w) le'
    grind [mem_live]
  · exact_mod_cast (Nat.cast_inj.2 (Set.ncard_eq_toFinset_card' (C.inUse t))).ge.trans (space t)

/-- The operations from the time `t` on; after each of them the qubits that are no longer in use are reset. -/
private theorem exists_good [Gates.Matrices G] (seated : ∀ t < C.steps.length + 1, Seated s place (C.live t))
    (mem_out : ∀ q, q ∈ Set.range out ↔ C.inputQubits ≤ q ∧ q < C.inputQubits + C.outputQubits) (k : ℕ) :
    ∀ t, t + k = C.steps.length →
      ∃ l : List (Move s G), (l.filterMap Sum.getLeft?).map (stepAt Fin.val) = (C.steps.drop t).map (stepAt place) ∧
        Good place (C.live t) out (C.steps.drop t) l := by
  induction k with
  | zero =>
    rintro _ rfl
    rw [List.drop_of_length_le (by simp)]
    refine ⟨[], rfl, good_nil (seated _ (by omega)) fun k => ?_⟩
    exact mem_live.2 (.inr (.inr ⟨le_rfl, ((mem_out _).1 ⟨k, rfl⟩).2⟩))
  | succ k ih =>
    intro t ht
    obtain ⟨l, same, good⟩ := ih (t + 1) (by omega)
    have lt : t < C.steps.length := by omega
    have split : C.live t ∩ C.live (t + 1) ∪ C.live t \ C.live (t + 1) = C.live t := by grind
    have kept := good.grow (L := C.live t ∩ C.live (t + 1)) (seated _ (by omega)) Finset.inter_subset_right
      (by grind [mem_live])
    obtain ⟨l', same', good'⟩ := kept.shrink (C.live t \ C.live (t + 1))
      (fun v hv => by have := Touches.take (D := C.steps) (q := v) (t + 1).le_succ; grind [mem_live])
      (split.symm ▸ seated t (by omega))
    have acts {q} (h : C.steps[t].elim (fun g => q ∈ Set.range g.qubit) (· = q)) : q ∈ C.live t :=
      mem_live.2 (.inr (.inl ⟨⟨_, List.mem_take_iff_getElem.2 ⟨t, by omega, rfl⟩, h⟩,
        .inl ⟨_, List.drop_eq_getElem_cons lt ▸ List.mem_cons_self, h⟩⟩))
    rw [List.drop_eq_getElem_cons lt]
    rw [split] at good'
    generalize C.steps[t] = step at acts
    obtain g | q := step
    · obtain ⟨g', moved, good''⟩ := good'.gate (seated t (by omega)) fun j => acts ⟨j, rfl⟩
      exact ⟨_, congrArg₂ _ moved ((congrArg _ same').trans same), good''⟩
    · exact ⟨_, congrArg₂ _ rfl ((congrArg _ same').trans same), good'.measure (seated t (by omega)) (acts rfl)⟩

end

/-- PAPER. After Definition 32.1, and overview: a circuit of space `s` can be executed on `s` qubits if a qubit may be
measured, reset to `|0⟩` and used again. The qubit `q` is put at `place q`. The elementary operations are the same, and
so is the joint distribution of the outcomes of the measurements and of the output. -/
theorem SpaceAtMost.exists_reuse [Gates.Matrices G] {C : QuantumCircuit G} (space : C.SpaceAtMost s) :
    ∃ (place : Fin (C.inputQubits + C.outputQubits + C.otherQubits) → ℕ) (l : List (Move s G))
    (input : Fin C.inputQubits ↪ Fin s) (output : Fin C.outputQubits ↪ Fin s),
      (l.filterMap Sum.getLeft?).map (stepAt Fin.val) = C.steps.map (stepAt place) ∧
      (∀ i, input i = place ((i.castAdd _).castAdd _)) ∧ (∀ k, output k = place ((k.natAdd _).castAdd _)) ∧
      ∀ x : Fin C.inputQubits → Bool,
        let start := Pi.single (spread input (.ofFnLE x)) 1
        (∀ T, chance l start (event (output ·) T) =
          chance (C.steps.map .inl) (Pi.single (C.join (.ofFn x) [] 0) 1) (event (C.inputQubits + ·.1) T)) ∧
        ∀ y, chance l start (event (output ·) fun _ => {y}) = C.prob x y := by
  let inp (i : Fin C.inputQubits) : Fin (C.inputQubits + C.outputQubits + C.otherQubits) := (i.castAdd _).castAdd _
  let out (k : Fin C.outputQubits) : Fin (C.inputQubits + C.outputQubits + C.otherQubits) := (k.natAdd _).castAdd _
  have mem_out q : q ∈ Set.range out ↔ C.inputQubits ≤ q ∧ q < C.inputQubits + C.outputQubits :=
    ⟨by rintro ⟨k, rfl⟩; simp [out], fun h => ⟨⟨q - C.inputQubits, by omega⟩, Fin.ext (Nat.add_sub_cancel' h.1)⟩⟩
  obtain ⟨place, seated⟩ := space.exists_seated
  obtain ⟨l, same, good⟩ := exists_good seated mem_out _ 0 (zero_add _)
  have first := seated 0 (by omega)
  have last := seated C.steps.length (by omega)
  have inp_live i : inp i ∈ C.live 0 := mem_live.2 (.inl i.2)
  have out_live k : out k ∈ C.live C.steps.length := mem_live.2 (.inr (.inr ⟨le_rfl, ((mem_out _).1 ⟨k, rfl⟩).2⟩))
  let input : Fin C.inputQubits ↪ Fin s := ⟨fun i => ⟨_, first.lt _ (inp_live i)⟩, fun i j e =>
    Fin.ext (congrArg (·.1) (first.inj _ (inp_live i) _ (inp_live j) (congrArg Fin.val e)) :)⟩
  let output : Fin C.outputQubits ↪ Fin s := ⟨fun k => ⟨_, last.lt _ (out_live k)⟩, fun i j e => Fin.ext
    (Nat.add_left_cancel (congrArg (·.1) (last.inj _ (out_live i) _ (out_live j) (congrArg Fin.val e)) :))⟩
  refine ⟨place, l, input, output, same, fun _ => rfl, fun _ => rfl, fun x => ?_⟩
  have joint T : chance l (Pi.single (spread input (.ofFnLE x)) 1) (event (output ·) T) =
      chance (C.steps.map .inl) (Pi.single (C.join (.ofFn x) [] 0) 1) (event (C.inputQubits + ·.1) T) := by
    have tidy : Clean place (C.live 0) (spread input (.ofFnLE x)) := fun k hk => by
      obtain ⟨lt, i, e, -⟩ : ∃ lt : k < s, ∃ i, input i = ⟨k, lt⟩ ∧ x i := by
        simpa [spread, BitVec.getLsbD_ofFnLE] using hk
      exact ⟨_, inp_live i, congrArg Fin.val e⟩
    have inner {w : Fin (C.inputQubits + C.outputQubits + C.otherQubits)} (hw : ¬w < C.inputQubits) :
        (C.join (.ofFn x) [] 0)[w.1] = false := by
      simp [join, hw]
    have start : lift place (C.live 0) (fun _ => false) (spread input (.ofFnLE x)) = C.join (.ofFn x) [] 0 := by
      refine BitVec.eq_of_getElem_eq fun w hw => (getElem_lift ⟨w, hw⟩).trans ?_
      by_cases lt : w < C.inputQubits
      · have mem : ⟨w, hw⟩ ∈ C.live 0 := inp_live ⟨w, lt⟩
        rw [ite_eq_left mem, BitVec.getLsbD_eq_getElem (first.lt _ mem)]
        exact (getElem_spread_of input.injective _ ⟨w, lt⟩).trans (by simp [join, lt])
      · rw [inner (w := ⟨w, hw⟩) lt]
        split
        · rw [BitVec.getLsbD_eq_getElem (first.lt _ ‹_›)]
          exact getElem_spread_off _ _ ⟨_, first.lt _ ‹_›⟩ fun i e =>
            lt (congrArg Fin.val (first.inj _ (inp_live i) _ ‹_› (congrArg Fin.val e)) ▸ i.2 :)
        · rfl
    rw [← pull_single (d := fun _ => false) tidy, start]
    refine good _ _ (fun y hy w hw => ?_) (fun _ _ _ => rfl) T
    obtain rfl : y = _ := by_contra fun ne => hy (Pi.single_eq_of_ne ne _)
    exact inner fun lt => hw (mem_live.2 (.inl lt))
  refine ⟨joint, fun y => (joint _).trans ((chance_steps ..).trans ?_)⟩
  rw [prob]
  refine congrArg _ (List.map_congr_left fun ψ _ => ?_)
  rw [Deferred.sum_join y fun z => ‖ψ z‖ ^ 2]
  simp only [weight, Finset.sum_filter]
  exact Finset.sum_congr rfl fun z _ => ite_congr (propext funext_iff) (fun _ => rfl) fun _ => rfl

end QL.Common.QuantumCircuit
