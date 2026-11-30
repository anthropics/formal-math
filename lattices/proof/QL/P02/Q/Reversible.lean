/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Machine.Run
import QL.Quantum.Listing.Reversible.Toffoli
import QL.Given.Interp.Coin
public import PaperDetails.Common.Circuit
public import PaperDetails.Common.Tree

/-! # Paper 2, Section 19.1: (Reversible computation) for the programs of the machine -/

public section

namespace QL.P02

open Common

attribute [local irreducible] compile

/-- PAPER. P02, after Fact 19.2 (Reversible computation); P03 (Reversible computation). The circuit `C` is a list of
NOT, controlled-NOT and Toffoli gates, each given by its controls and its target; it permutes the basis states of
registers of `n`, `m` and `w` qubits. The proof of Lemma 19.4 uses the same lemma `Toff.reversible_computation`. -/
theorem reversible_computation (V : Crypto.Prog Empty Empty) : ∃ d, ∀ (t n m : ℕ) (f : List Bool → List Bool),
    (∀ x, x.length = n → (f x).length = m ∧ ∃ S, DeterministicTime V x t (space := S) (· = f x)) →
    ∃ (w : ℕ) (C : List (List (Fin n ⊕ Fin m ⊕ Fin w) × (Fin n ⊕ Fin m ⊕ Fin w))),
      n + m + w + C.length ≤ (t + n + 2) ^ d ∧ (∀ g ∈ C, g.1.length ≤ 2 ∧ g.1.Nodup ∧ g.2 ∉ g.1) ∧ ∀ x y,
        C.foldl (fun z g => Function.update z g.2 (z g.2 ^^ g.1.all z)) (Sum.elim x (Sum.elim y fun _ => false)) =
          Sum.elim x (Sum.elim (fun k => y k ^^ (f (.ofFn x)).getD k false) fun _ => false) := by
  let ι := {q : ℕ × ℕ × ℕ × (List Bool → List Bool) //
    ∀ x, x.length = q.2.1 → (q.2.2.2 x).length = q.2.2.1 ∧ ∃ S, DeterministicTime V x q.1 (space := S) (· = q.2.2.2 x)}
  let Γ : Ctx := ⟨ι, fun _ => .nil, fun q => q.1.1 + q.1.2.1⟩
  have time : PBd Γ (·.1.1) := PBd.sz.of_le fun _ => Nat.le_add_right ..
  have inputs : PBd Γ (·.1.2.1) := PBd.sz.of_le fun _ => Nat.le_add_left ..
  let Δ := Γ.ext (fun _ => List Bool) fun q x => x.length = q.1.2.1
  choose S runs using fun p : Δ.ι => (p.1.2 p.2.1 p.2.2).2
  have value : Poly Δ fun p => p.1.1.2.2.2 p.2.1 := DeterministicTime.poly runs .var time.weaken
  have strings : Small Γ (fun _ => List Bool) fun q x => x.length = q.1.2.1 :=
    .of_le (by poly) fun i x hx => hx ▸ leafCount_bits_le x
  obtain ⟨_, bound, short⟩ := value.leafCount.of_ext strings
  have outputs : PBd Γ (·.1.2.2.1) := bound.of_le fun q =>
    have zeros := List.length_replicate (n := q.1.2.1) (a := false)
    ((q.2 _ zeros).1.ge.trans (length_lt_leafCount _).le).trans (short q _ zeros)
  obtain ⟨c₀, steps, few, eval⟩ := value.1
  obtain ⟨T, hT, le⟩ := few.of_ext strings
  let c := BinaryTree.comp (BinaryTree.pair (BinaryTree.quote .nil) .id) c₀
  let size (q : ι) := 2 ^ 27 * (c.size + (T q + 6) + q.1.2.1 + q.1.2.2.1 + 2) ^ 3
  have total : PBd Γ fun q => q.1.2.1 + q.1.2.2.1 + size q + size q := by poly [size]
  obtain ⟨d, hd⟩ := total.exists_le
  refine ⟨d, fun t n m f computes => ?_⟩
  let q : ι := ⟨(t, n, m, f), computes⟩
  let w := 2 * (compile c (T q + 6) n m).card
  let ins : List (Fin n ⊕ Fin m ⊕ Fin w) := .ofFn .inl
  let outs : List (Fin n ⊕ Fin m ⊕ Fin w) := .ofFn (.inr ∘ .inl)
  let spare : List (Fin n ⊕ Fin m ⊕ Fin w) := .ofFn (.inr ∘ .inr)
  have out_inj : Function.Injective (.inr ∘ .inl : Fin m → Fin n ⊕ Fin m ⊕ Fin w) :=
    Sum.inr_injective.comp Sum.inl_injective
  have apart : ins.Disjoint spare ∧ outs.Disjoint spare ∧ ins.Disjoint outs := by
    simp [List.disjoint_left, ins, outs, spare]
  obtain ⟨gates, ancillas, acts⟩ := Toff.reversible_computation c (T q + 6) ins outs spare
  simp only [ins, outs, List.length_ofFn] at gates ancillas acts
  let _ := Phase.none
  obtain ⟨valid, run⟩ := acts ⟨List.nodup_ofFn.2 out_inj, apart.2.2⟩ (by simp [spare, w])
    (List.nodup_ofFn.2 (Sum.inr_injective.comp Sum.inr_injective)) apart.1 apart.2.1
  have bounded : n + m + size q + size q ≤ (t + n + 2) ^ d := hd q
  refine ⟨w, _, le_trans (by simp only [size, q, w] at *; omega) bounded, valid, fun x y => ?_⟩
  have halts := (Eval.quote.pair .id).comp (eval ⟨q, .ofFn x, List.length_ofFn⟩)
  have answer : (List.range m).map ((answer c (T q + 6) (.ofFn x)).getD · false) = f (.ofFn x) :=
    (eval_compile _ _ _ List.length_ofFn).symm.trans (halts.eval_compile
      (by linarith [le q (.ofFn x) List.length_ofFn]) List.length_ofFn (computes _ List.length_ofFn).1)
  refine (run _ (by simp [spare])).trans (funext fun j => ?_)
  rw [Gate.flip, List.map_ofFn, show Sum.elim x _ ∘ Sum.inl = x from rfl, ← answer]
  obtain k | k | k := j
  · simp
  · erw [List.idxOf_ofFn out_inj k]
    simp
  · simp

end QL.P02
