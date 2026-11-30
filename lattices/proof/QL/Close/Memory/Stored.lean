/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Hosted.Shown
public import QL.Run.Memory.Access
public import QL.Run.Long.Library.Beads.Sort
public import QL.Close.Long.Basic
public import QLStatement.Base.Tie.Party.Marks
public import QL.Run.Memory.Stored.Basic
import QL.Data.Sizes.Total
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Trees
import QL.Run.Long.Rules.Flat
import QL.Run.Long.Rules.Cases
import QL.Num.Logs.Basic
public import QL.Text.Alg.Loops.Counter

/-! # Arrays inside subroutines: from `Stored` to `Feas` -/

public section

namespace QL

open QL.BinaryTree Alg Tape Keeper Mem

variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {T R : ι → ℕ}
  {M : ι → ℕ∞}

/-! ## Polynomial time: the memory is a list -/

namespace Mem

/-- What has been written, the newest entry first; a cell is named by the code of its number. -/
private abbrev Log : Type := List (BinaryTree × BinaryTree)

/-- The memory that the list holds. -/
private def Log.view (l : Log) : Arr BinaryTree := fun i => (l.find? (·.1 = enc i)).map (·.2)

/-- The answer to the code `v` of an access or a check, and the new list. -/
private def Log.serve (l : Log) (v : BinaryTree) : BinaryTree × Log :=
  if v.tl.hd ≠ nil then (nil, l) else if v.tl.tl.tl.hd = nil then (enc ((l.find? (·.1 = v.tl.tl.hd)).map (·.2)), l)
  else (nil, (v.tl.tl.hd, v.tl.tl.tl.tl) :: l)

private theorem Log.serve_eq (l : Log) (q : cellSig.Query) :
    (l.serve (InterfaceCode.q (S := noInterface ⊞ cellSig) (.inr q))).1 =
    @enc _ (InterfaceCode.a q) (cells q l.view).1 ∧
      (l.serve (InterfaceCode.q (S := noInterface ⊞ cellSig) (.inr q))).2.view =
      (cells q l.view).2 := by
  rcases q with ⟨i | ⟨i, a⟩, _⟩ | _
  exacts [⟨rfl, rfl⟩, ⟨rfl, funext fun j => by
    change ((((enc i, a) :: l).find? _).map _) = Function.update l.view i (some a) j
    obtain rfl | ne := eq_or_ne j i
    exacts [by simp, by simp [Log.view, ne, enc_inj, ne.symm]]⟩, ⟨rfl, rfl⟩]

private theorem Log.serve_le (l : Log) (v : BinaryTree) : leafCount (l.serve v).2 ≤ leafCount l + (v.size + 1) := by
  unfold Log.serve
  split_ifs with _ h
  any_goals exact le_self_add
  rcases v with _ | ⟨_, _ | ⟨_, _ | ⟨k, _ | ⟨_, a⟩⟩⟩⟩ <;> try exact (h rfl).elim
  change k.size + a.size + leafCount l ≤ _
  simp only [size]
  omega

private theorem poly_serve {Γ : Ctx} {l : Γ.ι → Log} {v : Γ.ι → BinaryTree} (hl : Poly Γ l) (hv : Poly Γ v) :
    Poly Γ fun i => (l i).serve (v i) := by
  unfold Log.serve
  poly

/-- Codes of size at most `K` are served. -/
private noncomputable def fromLog (K : ℕ) (v : BinaryTree) (l : Log) : Alg noInterface (Option (BinaryTree × Log)) :=
  .pure (if v.size ≤ K then some (l.serve v) else none)

/-- The value of the calls if the list holds the memory. -/
private noncomputable def fromLogFn (w R : ℕ) {ω : Type} (E : FnT noInterface ω) :
    FnT (noInterface ⊞ cellSig) (Log × ω) :=
  fun q f μ => cells.fnOn (Fits w R) E q (fun a ν => ⨆ (l : Log) (_ : l.view = ν.1), f a (l, ν.2)) (μ.1.view, μ.2)

private theorem lodged_fromLog {α : Type} [Enc α] {t : Alg (noInterface ⊞ cellSig) α} {u : Alg noInterface α}
    {w R K : ℕ} (acts : ActsAs ⊤ w R t u)
    (short : t.Asks (AllowedAnswers.add ⊤ cellAns) fun q => (InterfaceCode.q q).size ≤ K) :
    Lodged (AllowedAnswers.add ⊤ cellAns) ⊤ t (fromLog K) (fromLogFn w R) [] u where
  good hE := .of_apply fun q _ g c le μ => (good_fnOn hE fun _ _ => Fits.ans).le_apply q _ _ c (fun a ha ν =>
    iSup₂_le fun l e => (le a ha _).trans
      (add_le_add_right (le_iSup₂_of_le (f := fun (l : Log) _ => g a (l, ν.2)) l e le_rfl) c)) _
  serves y _ := by
    rintro (q | q) o f μ
    · exact q.elim
    · obtain ⟨answer, memory⟩ := μ.1.serve_eq q
      rw [fromLog, ite_eq_left (short _ o)]
      exact le_iInf fun _ => le_iSup₂_of_le _ memory (le_of_eq (congrArg (f · _) answer))
  cheap hE f μ := by
    have good := good_fnOn (δ := cells) (pre := Fits w R) hE fun _ _ => Fits.ans
    refine le_trans ?_ (acts.le _ _ _ f (fun _ => none) μ hE)
    conv_lhs => rw [← t.subst_ask]
    refine wp_subst_marked (R := fun ν' ν => ν'.1.view = ν.1 ∧ ν'.2 = ν.2) ?_ (good.price 0) le_rfl ?_ ?_ ⟨rfl, rfl⟩
    · rintro v x' x le ⟨l, ν⟩ ⟨_, _⟩ ⟨rfl, rfl⟩
      exact Marking.mono_apply v (fun ξ => le (l, ξ) (_, ξ) ⟨rfl, rfl⟩) ν
    · rintro q - f' f le ⟨l, ν⟩ ⟨_, _⟩ ⟨rfl, rfl⟩
      exact good.le_apply q (fun a ξ => ⨆ (l : Log) (_ : l.view = ξ.1), f' a (l, ξ.2)) f 0 (fun a ha ξ =>
        iSup₂_le fun l' e => (le a ha (l', ξ.2) ξ ⟨e, rfl⟩).trans le_add_self) (l.view, ν)
    · rintro a - _ _ ⟨-, e⟩
      exact e ▸ le_rfl

end Mem

/-- Polynomial time, no long objects: a program without stacks and without random access. The arrays are served from a
list of all writes, and each read scans it. -/
theorem Stored.toFeas {Γ : Ctx} {T R : Γ.ι → ℕ} {M : Γ.ι → ℕ∞} {β : Γ.ι → Type} [∀ i, Enc (β i)]
    {u : ∀ i, Alg noInterface (β i)} {pace : Pace} (h : Stored Γ (fun _ => []) T M R (fun _ => ⊤) u) (hT : PBd Γ T) :
    Feas Γ (fun _ => ⊤) u := by
  obtain ⟨n, time, rounds⟩ := h.events
  obtain ⟨w, t, -, paced, acts⟩ := h
  obtain ⟨E, hE, events⟩ := paced.events
  have big := paced.toBig hT (by rintro _ (⟨⟨⟩⟩ | _ | _) - <;> exact ⟨rfl, fun _ => rfl⟩)
  obtain ⟨K, hK, asks⟩ := id big.asks
  refine (big.lodged (by rintro _ (⟨⟨⟩⟩ | _ | _) - <;> exact ⟨rfl, fun _ => rfl⟩) (hE.bd hT) events
    (fun i => lodged_fromLog (acts i) ((asks i).mono fun _ h => h.1)) .nil (hK.add (.const 1)) ?grow ?served
    (fun i => (acts i).onto) ⟨_, .const 0, fun _ q => q.elim⟩ rounds).brisk ⟨n, time.bd hT, rounds⟩
  case grow =>
    rintro i v l _ rfl r served
    obtain ⟨short, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 served
    exact (Log.serve_le ..).trans (by omega)
  case served =>
    intro z hz
    let Δ := Γ.raw (fun _ => BinaryTree × Log) fun i p => leafCount p.2 ≤ z i ∧ ¬(fromLog (K i) p.1 p.2).Out ⊤ none
    have short (p : Δ.ι) : p.2.1.1.size ≤ K p.1 := by_contra fun long => p.2.2.2 (ite_eq_right long).symm
    have code : Poly Δ fun p => p.2.1.1 := ⟨Computes.inp.tl.hd, (hK.le Ctx.Le.refl.raw).of_le short⟩
    have list : Poly Δ fun p => p.2.1.2 := ⟨Computes.inp.tl.tl, (hz.le Ctx.Le.refl.raw).of_le fun p => p.2.2.1⟩
    exact (Feas.pure (poly_serve list code).some).congr fun p => by rw [fromLog, ite_eq_left (short p)]

end QL
