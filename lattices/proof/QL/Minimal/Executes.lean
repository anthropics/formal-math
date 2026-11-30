/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Minimal.ToldDegree
public import QL.P01.Claims.Programs.Performed
public import QL.P01.SIS.Text
public import QLStatement.P01.Witnesses
public import Crypto.Spec.Solves
import QL.Machine.Text.Respells

/-! # The programs of the minimal statements execute the printed algorithms -/

public section

namespace QL.Minimal

open Alg Crypto Machine ModuleLattices

theorem sameText_silence (R : Prog (Adjoin Empty) Empty) [own : Withheld none R] :
    SameText (silence R).withCoin (silence R) := by
  refine ⟨R, ((Respells.renameCalls id).comp (.mapNames _)).ext (.renameCalls _) (fun | none, out => (out rfl).elim) ?_
    R own.withholds, rfl⟩
  rintro (_ | _ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _) flat
  case call.name o => obtain _ | ⟨⟨⟩⟩ := o; rfl
  all_goals first | rfl | cases flat

theorem sameText_long (s : Source) : SameText s.long.withCoin s.long := sameText_silence _

theorem asks_twice {S : Interface} {t : Alg S (List Bool)} {ans valid} (h : t.Asks ans valid) :
    (twice t).Asks ans valid :=
  h.bind fun _ _ => h.bind fun _ _ => .pure

variable {stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))} {T₀ : Stopping} (paper : Budgeted stop T₀)
  {s : Source} {Q : ℕ}
include paper

/-- Two runs of the algorithm of Corollary 9.11. -/
theorem queriesTwiceTold {shape} {t : ℕ → ℕ → List Bool → Alg filtSig (List Bool)}
    (room : ∀ a, Q * (2 * 2 ^ a + 2) ^ 2 ≤ s.words (2 ^ a :: shape)) (asking : ∀ a x, Asking (t a (2 ^ a) x) (1 + a))
    (conducts : ∀ a, ∃ N, Conducts s (2 ^ a :: shape) N fun x => twice (answered stop (1 + a) (t a (2 ^ a) x))) :
    @QueriesTwiceTold (settings T₀) s.long shape Q t := fun a => by
  obtain ⟨_, run⟩ := conducts a
  simp only [answered, queried_eq (stop := stop)] at run
  exact paper.finding.performsTold (sure_certAns paper.certifies) run (room a)
    fun x => asks_twice ((asks_queried (asking a x)).bind fun _ _ => .pure)

theorem listsTwice {ι : Type} {sets : List ι} {told Q : ι → ℕ} {c : ℕ}
    {t : ∀ [MLWE.radiusTask.Method], ι → ℕ → ℕ → List Bool → Alg filtSig (List Bool)}
    (h : ∀ p ∈ sets, RunsTwice stop s c (told p) (Q p) (t p)) :
    ListsTwice s.long.withCoin {p | p ∈ sets} ([told ·]) Q @t :=
  ⟨paper.choices, inferInstance, _, quickRadius, sameText_long s, fun p mem => queriesTwiceTold paper
    (fun a => two_mul (2 ^ a) ▸ (h p mem).room a) (h p mem).asking
      fun a => ((h p mem).conducts a).imp fun _ => And.left⟩

/-- Two runs of the algorithm of Theorem D (a). -/
theorem performsTold_sisText {J} (circuits : DgsJobs (chainOnly stop) J) : ∃ δ, ∀ {d k a κ ps N L₀}, 1 ≤ d → d < k →
    (Conducts s ps N fun x => twice (SIS.sisRun (chainOnly stop) (dgsDraw J) a κ d k x)) → L₀ ≤ s.words ps →
      PerformsTold s.long ps L₀ (fun x => twice (SIS.sisText a κ d k x)) (@TryingDrawing _ (settings T₀) δ) := by
  obtain ⟨δ, drawing⟩ := circuits.drawing paper
  exact ⟨δ, fun hd hk run room =>
    performsTold_both paper drawing run room fun x => asks_twice (SIS.sisText_asks hd hk x)⟩

end QL.Minimal
