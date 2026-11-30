/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Words.Asked
import QL.Quantum.Uniform.Template.Flat
public import QL.Quantum.Uniform.Template.Calls
public import QL.Quantum.Texts.Calls.Serves
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! # One run of a template that carries out a printed circuit -/

public section

namespace QL

variable [HMode] [Phase] [Among] {Q : QCtx} {a o N c r : Q.par.ι → ℕ} {Y : Q.all.ι → Type} [∀ j, Enc (Y j)]
  {P : ∀ j, Y j → Prop} {R : ∀ j ⦃a o⦄ (𝓢 : Socket a o), Caller 𝓢.W (r (Q.π j)) (Y j)} {tight : Tally}

/-- The template is run once; `dec` reads every tree as an output. The job is constructed from the parameters and reads
the input from a register; once it is written, it can be run again. -/
theorem HCalls.once (h : HCalls Q a o N c r P (fun 𝓑 j => R j (𝓑.socket (a (Q.π j)) (o (Q.π j)))) tight)
    {dec : ∀ j, BinaryTree → Y j} (hd : Poly (Q.on fun _ => BinaryTree) fun p => dec p.1 p.2.1)
    (de : ∀ j y, dec j (enc y) = y) :
    ∃ t : ∀ j, Alg holeSig (Y j),
      HFast Q.all (fun j => a (Q.π j)) (fun j => o (Q.π j)) (fun j => N (Q.π j) + 1) (fun j => c (Q.π j)) t ∧
      (∀ j, (t j).Event ∧ Follows (a (Q.π j)) (o (Q.π j)) (.once (R j)) (t j) ∧
        ∀ (β : Q.Box a o j) μ, (R j ((Plug.single β).socket (a (Q.π j)) (o (Q.π j)))).HasLaw (W := β.W) β.adv μ →
          (env : Among.ok β.env := by trivial) → (t j).Dist (holeLaws β) μ) ∧
      (∃ S : Q.par.ι → HReader, let J j := (S (Q.π j)).job (Q.all.inp j).prefixCode
        (∀ j, (t j).Lists [J j]) ∧ Poly Q.all J ∧ HFast (Q.all.ext _ fun j y => y = J j) (fun x => a (Q.π x.1))
          (fun x => o (Q.π x.1)) (fun x => N (Q.π x.1) + 1) (fun x => c (Q.π x.1)) fun x => t x.1) ∧
      ∀ j, (∀ k, (t j).total holeAns (fun _ => k) ≤ k) ∧
        (t j).Asks holeAns fun J =>
          J.calls ≤ c (Q.π j) ∧ (c (Q.π j), J.gates.tally lastRegister) ∈ tight ∧ J.r = r (Q.π j) := by
  obtain ⟨w, D, l, hJ, ⟨m, hm, cost⟩, counted, H⟩ := h.loaded
  choose wf calls spells using H
  let out j l := dec j (BinaryTree.parse l)
  have ho : Poly (Q.on fun _ => List Bool) fun p => out p.1 p.2.1 := hd.atExt (.val_parse .var) fun _ => trivial
  have hQ : Q.Ok := have ⟨_, built, _⟩ := h.built; built.ok
  let J j := (HReader.mk ⟨_, _, D (Q.π j)⟩ (l _)).job (Q.all.inp j).prefixCode
  have written := HFast.run (Γ := Q.all.ext _ fun j y => y = J j) (J := fun x => J x.1) (out := fun x => out x.1)
    (Poly.var.congr fun x => x.2.2) (ho.feed (f := out) Ctx.Le.refl.ext.ext .var fun _ => trivial)
    (fun x => wf x.1) (hQ.pbd hm).weaken (fun x => cost x.1) fun x => calls x.1
  refine ⟨fun j => (J j).run (out j), (written.le (.cut (P := fun j y => y = J j) .refl hJ fun _ => rfl) :),
    fun j => ⟨trivial, fun 𝓑 ready => ?_, fun β μ law env f => ?_⟩,
    ⟨fun i => ⟨⟨w i, _, D i⟩, l i⟩, fun j => .first .ask fun _ => .pure, hJ, written⟩,
    fun j => ⟨fun _ => HJob.total_run .., HJob.asks_run ⟨calls j,
      (HJob.tally_load (J := ⟨_, _, D (Q.π j)⟩)).symm ▸ counted _, rfl⟩⟩⟩
  · let V : Server ⟨Unit, fun _ => Y j⟩ :=
      ⟨fun _ => (HReader.mk ⟨_, _, D (Q.π j)⟩ (l _)).job (Q.all.inp j).prefixCode, fun _ => out j⟩
    exact ⟨_, V, rfl, .ask (V := V) (q := ()) ⟨wf j, ((spells j 𝓑 ready.good).runs (de j)).tries⟩⟩
  · rw [law.unique (((spells j _ (Plug.good_single env)).runs (de j)).hasLaw (wf j)), HJob.wp_run, PMF.tsum_map_mul]
    exact zero_add _

end QL
