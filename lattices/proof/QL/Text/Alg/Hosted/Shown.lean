/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Records.Shown

/-! # Hosts that show more -/

public section

namespace QL.Alg

variable {S S' S'' : Interface} {σ ρ α E : Type}

private theorem same {β : Type} (y : α ⊕ β) : Sum.LiftRel Eq Eq y y := by cases y <;> constructor <;> rfl

variable {t : Alg S α} {h h' : Host S S' σ} {s : σ} {l : List E}

theorem Shown.hosted {D : Display S' E} {o} (le : ∀ q s l o, (h q s).Shown D l (some o) → (h' q s).Shown D l (some o))
    (run : (t.hosted h s).Shown D l (some o)) : (t.hosted h' s).Shown D l (some o) := by
  induction t generalizing s l with
  | pure | note => exact run
  | ask q => exact le _ _ _ _ run
  | bind t k ih ih' =>
    obtain ⟨_, _ | r, _, first, rest, rfl⟩ := shown_bind.1 run
    exacts [(ih first).bind rest, (ih first).bind (ih' _ rest)]
  | loop b x ih =>
    obtain ⟨_, run, rfl⟩ := run.simulate (R := Eq) (Q := Eq) (start := rfl) (by
      rintro p _ l y rfl round
      obtain ⟨o, seen, rfl⟩ := shown_map.1 round
      exact ⟨_, shown_map.2 ⟨o, ih _ seen, rfl⟩, same _⟩)
    exact run

/-- The same under a second host. -/
theorem Shown.hosted_hosted {D : Display S'' E} {g : Host S' S'' ρ} {r : ρ} {o}
    (le : ∀ q s r l o, ((h q s).hosted g r).Shown D l (some o) → ((h' q s).hosted g r).Shown D l (some o))
    (run : ((t.hosted h s).hosted g r).Shown D l (some o)) : ((t.hosted h' s).hosted g r).Shown D l (some o) := by
  induction t generalizing s r l with
  | pure | note => exact run
  | ask q => exact le _ _ _ _ _ run
  | bind t k ih ih' =>
    obtain ⟨_, _ | ⟨_ | a, r⟩, _, first, rest, rfl⟩ := shown_bind.1 run
    exacts [(ih first).bind rest, (ih first).bind rest, (ih first).bind (ih' _ rest)]
  | loop b x ih =>
    obtain ⟨_, run, rfl⟩ := run.simulate (R := Eq) (Q := Eq) (start := rfl) (by
      rintro p _ l y rfl round
      obtain ⟨o, seen, rfl⟩ := shown_map.1 round
      obtain ⟨_, _, _, first, rest, rfl⟩ := shown_bind.1 seen
      exact ⟨_, shown_map.2 ⟨o, (ih _ first).bind rest, rfl⟩, same _⟩)
    exact run

end QL.Alg
