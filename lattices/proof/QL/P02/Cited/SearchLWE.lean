/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Cited.SSTX09.Main
public import QL.Cited.MM11.Main
public import QLStatement.P02.SearchLWE
import QL.Quantum.Texts.Calls.Obeys
import QL.P02.QKit

/-! # The two results on search LWE that Section 18.3 of paper 2 cites, for programs -/

public section

/-! ## [MM11] -/

namespace QL.MM11

open Common Alg

/-- The inputs of the program. -/
private structure Input : Type where
  (n m q : ℕ)
  [prime : Fact q.Prime]
  δ : ℚ
  pos : 0 < δ
  x : Samples (ZMod q) (ZMod q) m n

attribute [local instance] Input.prime

/-- Nothing is assumed. [MM11] Proposition 4.10 (ii). -/
theorem exists_proposition410 : ∃ᵈ s : MadeAfter, Proposition410 s.oalg := by
  let u (i : Input) : ℕ := i.n + i.m + i.q + ⌈1 / i.δ⌉₊
  let Γ := told u fun i => ((i.n, i.m, i.q, i.δ), i.x)
  have given : Poly Γ fun i => (UnaryNumber.mk (u i), (i.n, i.m, i.q, i.δ), i.x) := .given
  have unary {a : Input → ℕ} (ha : Poly Γ a) (le : ∀ i, a i ≤ u i) : PolyU Γ a := .of_le ha given.fst le
  have fast : Fast Γ (fun _ _ => 2) fun i => invert i.δ i.x :=
    fast_invert (unary (by poly) (by grind)) (unary (by poly) (by grind)) (unary (by poly) (by grind)) (by poly)
      Input.pos ((PolyU.bd given.fst).of_le fun _ => Nat.le_add_left ..) given.snd.snd
  obtain ⟨s, carries⟩ := fast.exists_untold (of_input fun _ => by poly)
  obtain ⟨E, -, events⟩ := fast.events
  refine ⟨s, rfl, sft, kernels, fun n m q _ δ h =>
    ⟨fun x => (carries ⟨n, m, q, δ, h.pos, x⟩).executes, fun χ 𝒪 adv => ?_⟩⟩
  choose W dist using fun x => exists_dist_ask (events ⟨n, m, q, δ, h.pos, x⟩) 𝒪
  exact ⟨W, fun x => (carries ⟨n, m, q, δ, h.pos, x⟩).law fun _ below => below.eq_of_dist (dist x),
    le_finds 𝒪 h adv dist⟩

end QL.MM11

/-! ## [SSTX09] -/

namespace QL.SSTX09

open Common Alg P02

/-- The numbers and the solver. -/
private structure Input : Type where
  (n m q N : ℕ)
  [nq : NeZero q]
  (c α2 : ℚ)
  V : QuantumCircuit
  reads : Reads q N c
  params : Params n m q α2
  wf : V.WellFormed

attribute [local instance] Input.nq P02.Turns.machine

/-- Nothing is assumed. [SSTX09] Theorem 4.1; the bound is positive for `ε³ > 160 · 2^(-n)`. -/
theorem exists_theorem41 : ∃ᵈ s : MadeQ, Theorem41 s.qalg cLoss := by
  let Γ : Ctx :=
    .given fun x : Input => (UnaryNumber.mk x.n, UnaryNumber.mk x.m, (x.q, x.N, x.c, x.α2),
      UnaryNumber.mk x.V.inputQubits, UnaryNumber.mk x.V.outputQubits)
  have known :
      Poly Γ fun x => (UnaryNumber.mk x.n, UnaryNumber.mk x.m, (x.q, x.N, x.c, x.α2), UnaryNumber.mk x.V.inputQubits,
        UnaryNumber.mk x.V.outputQubits) := .given
  let _ := Alphabet.of Crypto.Gate
  have tests : Fact HMode.allow := ⟨trivial⟩
  obtain ⟨𝒮, ⟨t, does⟩, success⟩ := exists_does_solve (Γ := Γ) (N := Input.N) (c := Input.c) (α2 := Input.α2)
    (.of known.un_leafCount .sz) known.fst known.snd.fst known.snd.snd.snd.fst known.snd.snd.snd.snd (by poly) (by poly)
    (by poly) (by poly) Input.reads Input.params
  let written (y : Σ x : Input, Matrix (Fin x.n) (Fin x.m) (ZMod x.q)) :=
    ((y.1.n, y.1.m, y.1.q, y.1.N, y.1.c, y.1.α2), y.1.V, y.2)
  have input : Poly (told (fun _ => 0) written) fun y => (UnaryNumber.mk 0, written y) := .given
  have hV : Poly (told (fun _ => 0) written) (·.1.V) := input.snd.snd.fst
  have hA : Poly (told (fun _ => 0) written) (·.2) := input.snd.snd.snd
  have hm := (hA.app (Poly.fin_mk (h := fun y : Σ x : Input, _ => y.1.params.one_le) (.const 0))).enum_of_fun.un
  have numbers : (told (fun _ => 0) written).Le Γ (·.1) :=
    Poly.le_given (hA.enum_of_matrix.un.mk (hm.mk (input.snd.fst.snd.snd.mk (hV.circuit_a.mk hV.circuit_o))))
  obtain ⟨s, runs⟩ := (does.fast.le (numbers.cut hA fun _ => trivial)).exists_runner (.const 1) hV (·.1.wf)
  have solves {n m q N} [NeZero q] {c α2 : ℚ} (reads : Reads q N c) (h : Params n m q α2) :
      Solves s.qalg cLoss c α2 (readAt (n := n) m q N c √α2) := fun V wf => by
    let x : Input := ⟨n, m, q, N, c, α2, V, reads, h, wf⟩
    refine ⟨𝒮 x (V.box wf V.blank), fun A => ⟨(runs ⟨x, A⟩).1 _ fun _ below => ?_,
      (runs ⟨x, A⟩).2 _ (does.follows ⟨x, A, trivial⟩)⟩, ?_⟩
    · obtain ⟨_, dist, rfl⟩ := does.exists_law ⟨x, A, trivial⟩ (V.box wf V.blank) trivial
      exact below.eq fun f => (dist f).le
    · rw [← V.orc_box wf (E := .trivial)]
      exact success x _ trivial
  refine ⟨s, inferInstance, inferInstance, fun n m q _ α2 hn hq hm hα small => ⟨fun p => ?_, ?_⟩⟩
  · rw [← readAt_two_pow]
    exact solves (reads_two_pow hq.two_le) ⟨hn, hq, hm, hα, small⟩
  · rw [← readAt_round]
    exact solves (reads_round hq.two_le) ⟨hn, hq, hm, hα, small⟩

end QL.SSTX09
