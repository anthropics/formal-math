/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Format.Printed
import QL.P01.Data.Input.Bits
import QL.Run.Texts.Sampling
public import QLStatement.P01.Lemmas.AppendixC.Bits

/-! # Sampling instances in the bit length of Definition C.2 -/

public section

namespace QL

/-- The matrices and the center of every sampling instance have at most `K` bits in the sense of Definition C.2. -/
@[expose] def InstanceBits (K : ℕ) : SamplingAndCoins.Query → Prop := Sum.elim (fun I => bits (I.b, I.S, I.c) ≤ K) ⊤

theorem InstanceBits.mono {K K' : ℕ} (h : K ≤ K') : ∀ q, InstanceBits K q → InstanceBits K' q
  | .inl _, e => le_trans e h
  | .inr _, _ => trivial

theorem PBd.instance_bits {Γ : Ctx} {K} (hK : PBd Γ K) :
    Γ.Bdd fun x m => ∀ I : SamplingInstance, leafCount I ≤ K x → bits (I.b, I.S, I.c) ≤ m := by
  have hI : Poly (Γ.ext (fun _ => SamplingInstance) fun x I => leafCount I ≤ K x) fun p => p.2.1 := .var
  exact (hI.instance_b.mk (hI.instance_S.mk hI.instance_c)).bits_bd.of_ext (.of_le hK fun _ _ => id)

/-- A call on a sampling instance of dimension at most `D`, of at most `K` bits as it is encoded and of at most `K'`
bits in the sense of Definition C.2, or a request for at most `K` random bits. The paper has one bound for both. -/
@[expose] def SampleFits (D K K' : ℕ) (q : SamplingAndCoins.Query) : Prop := OnInstanceOf D K q ∧ InstanceBits K' q

theorem SampleFits.mono {D D' K K' L L' : ℕ} (h : D ≤ D') (h' : K ≤ L) (h'' : K' ≤ L') (q)
    (e : SampleFits D K K' q) : SampleFits D' L L' q :=
  ⟨e.1.mono h h' q, e.2.mono h'' q⟩

theorem exists_fits :
    ∃ᵈ e : ℕ, ∀ {D Y : ℕ}, 2 ≤ Y → ∀ q, OnInstance D q → (InterfaceCode.q q).size ≤ Y → SampleFits D Y (Y ^ e) q := by
  obtain ⟨m, hm, bits⟩ := (PBd.sz (Γ := ⟨{Y // 2 ≤ Y}, fun _ => .nil, (·.1)⟩)).instance_bits
  obtain ⟨e, he⟩ := hm.exists_le_pow (·.2)
  refine ⟨e, fun {D Y} hY q h size => ⟨onInstanceOf_of_size q h size, ?_⟩⟩
  obtain I | n := q
  exacts [(bits ⟨Y, hY⟩ I ((Nat.le_add_left ..).trans size)).trans (he ⟨Y, hY⟩), trivial]

end QL
