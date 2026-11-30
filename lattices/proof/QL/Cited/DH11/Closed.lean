/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.DH11.Main
public import QL.Cited.Mic08.Closed
import QL.Algo.Lattice.Basis.Solve

/-! # [DH11, Theorem 2] on the trusted machine

Euclidean norm, rank `n ≥ 1` in dimension `d`, `γ ≥ 1`. The queries are bases of rank at most `n + 1` in dimension
`d + 1`. -/

public section

namespace QL.Common.DH11

/-- Oracles for `SVP_γ` in ranks at most `n` exist. -/
theorem total_SVPle {d n : ℕ} {γ : ℝ} (hγ : 1 ≤ γ) : (SVPle d n γ).Total :=
  Search.total_all fun _ h => total_SVP h.1 hγ

private theorem red_cvpSvp : SoundRed 1 (fun n γ d => CVPIn n (γ ^ 2 * √n) d)
    (fun n γ d => SVPle (d + 1) (n + 1) γ) (fun x => cvpSvp x) fun n γ d _ => (SVPle (d + 1) (n + 1) γ).IsInstance where
  sound hn hγ := sound_cvpSvp hγ hn
  posed := id
  fits hγ := .all fun _ _ => fits_SVP hγ
  dim hx _ := hx.fst.enum_of_matrix.un.un_succ
  time short solves hg hx pos one le basis :=
    brisk_cvpSvp (short.mono fun _ _ _ => trivial) solves hg hx pos one le basis

/-- [DH11, Theorem 2] -/
theorem exists_cvpSvp : ∃ᵈ (s : Tape.Source × ℕ) (k : ℕ), Theorem2 (asker s) k := by
  obtain ⟨s, k, via⟩ := Mic08.exists_via red_cvpSvp total_SVPle
  exact ⟨s, k, inferInstance, via⟩

end QL.Common.DH11
