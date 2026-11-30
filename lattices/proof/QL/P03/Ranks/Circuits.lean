/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Built.Universal.Composition.Unit
public import QL.P03.Ranks.Theorem
import QL.Quantum.Built.Universal.Composition.Calls
import QL.Close.Short.FP
import QL.Quantum.Built.Universal.Unitary

/-! # Paper 3, Sections 19.2 and 20: the solvers for LWE as circuits -/

public section

namespace QL.P03

open QL.Common Real

/-- The programs and the exponent, from their data. -/
@[expose] def makers (x : Machine.Source × Machine.Source × ℕ) : Makers := ⟨x.1.plain, x.2.1.plain, x.2.2⟩

variable {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G]

/-- CLOSING. The parameter `i` determines what is given, and the circuit. -/
theorem Units.exists_makers [Letters G] [Gates.Equipped G] [Gates.Bounded G] [HMode] [Phase] [Among] [Hosts G]
    {ι : Type} [Enc ι] {Hyp : Cond ι} {k m q p c : ι → ℕ} [∀ i, NeZero (q i)] {α : ι → ℝ} {a' o' B T}
    (hT : Units Hyp (ByLwe k m q p α) c a' o' B T) (env : Among.ok (Letters.env G)) {δ : ι → Type}
    [∀ i, Enc (δ i)] {g : ∀ i, δ i} {V : ι → QuantumCircuit G} (wf : ∀ i, (V i).WellFormed)
    (hyp : ∀ i, Hyp (i, ⟨(V i).inputQubits⟩, ⟨(V i).outputQubits⟩) ((V i).box (wf i) (V i).blank (Letters.env G)))
    (hi : Poly (.given fun i => (g i, unary (V i).inputQubits, unary (V i).outputQubits)) fun i => i)
    (ok : Template G → Prop := ⊤) (shape : ∀ w, ok ((T w).template G) := by exact fun _ => trivial) :
    ∃ᵈ (s : Machine.Source) (s' : Machine.Source) (e : ℕ), ∀ i (Q : ℝ), c i ≤ Q →
      Makers.Build ⟨s.plain, s'.plain, e⟩ (g i) (V i) (B i) Q (k i) (m i) (q i) (p i) (α i) ok := by
  have input : Poly (.given fun i => (g i, unary (V i).inputQubits, unary (V i).outputQubits)) _ := .given
  have ha := PolyU.of_unary input.snd.fst
  have ho := PolyU.of_unary input.snd.snd
  have par := le_par (w := fun i => (i, ⟨(V i).inputQubits⟩, ⟨(V i).outputQubits⟩)) hi ha ho
  obtain ⟨poly, ⟨n, hn, gates⟩, -⟩ :=
    Composes.of (G := G) (hT.poly.le par) (hT.cost.le par) ha.bd ho.bd fun _ => le_rfl
  obtain ⟨d, hd⟩ := (hn.max ((PBd.const 6).mul (hT.cost.le par))).exists_le
  have whole : Poly (.given fun i => (g i, V i)) _ := .given
  have registers :
      Poly (.given fun i => (g i, V i)) fun i => (g i, unary (V i).inputQubits, unary (V i).outputQubits) :=
    whole.fst.mk ((Poly.unary whole.snd.circuit_a).mk
      (.unary whole.snd.circuit_o))
  have forget :
      (Ctx.given fun i => (g i, V i)).Le (.given fun i => (g i, unary (V i).inputQubits, unary (V i).outputQubits))
        fun i => i :=
    registers.le_given
  obtain ⟨s, C, circuit⟩ :=
    Poly.exists_fp (f := fun i => (T (i, ⟨(V i).inputQubits⟩, ⟨(V i).outputQubits⟩)).circuit (V i).trim)
    (poly.le (forget.cut whole.snd fun _ => trivial))
  obtain ⟨s', C', template⟩ := ((hT.poly.le par).hunit_template (G := G)).exists_fp
  replace circuit := circuit (C + C' + d) (by omega)
  replace template := template (C + C' + d) (by omega)
  refine ⟨s, s', C + C' + d, fun i Q hQ => ?_⟩
  let w : Par ι := (i, ⟨(V i).inputQubits⟩, ⟨(V i).outputQubits⟩)
  have size_le :
      max (n i) (6 * (T w).cost) ≤
        (bitSize (g i, unary (V i).inputQubits, unary (V i).outputQubits) + 2) ^ (C + C' + d) :=
    (hd i).trans ((Nat.pow_le_pow_left (Nat.add_le_add_right (leafCount_le_length_bitsOf _) 2) d).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have wf' := HUnit.WF.circuit (C := (V i).trim) (hT.wf w) (wf i).trim
  obtain ⟨_, copied⟩ := exists_copied (G := G) Gates.Equipped.own (T w)
  dsimp only [Makers.Build]
  refine ⟨circuit.1, template.1, inferInstance, (T w).circuit (V i).trim, (T w).template G, circuit.2 i,
    template.2 i, wf', HUnit.unitary_circuit, ?_, ?_, ⟨_, copied (V i) (hT.wf w)⟩,
    HUnit.implements_circuit (wf i) (hT.wf w), (hT.builds w).template (wf i) (hT.wf w) env, shape w, ?_, ?_⟩
  · rw [orc_circuit_trim (hT.wf w) (wf i)]
    exact le_trans (by norm_num) (hT.post w _ env (hyp i)).2
  · exact (Nat.cast_le.2 (HUnit.calls_template.trans_le (hT.calls w))).trans hQ
  · exact HUnit.size_template_le.trans ((le_max_right ..).trans size_le)
  · exact (gates i _ rfl rfl).trans (Nat.mul_le_mul_right _ ((le_max_left ..).trans size_le))

/-! ## Lemma 19.3 and Corollary 19.4 -/

variable (G)

/-- The situations of Lemma 19.3. -/
structure ThreeAt : Type where
  (N k q p : ℕ)
  (α f : ℝ)
  V : QuantumCircuit G
  range : InvertRange (2 ^ 8) N k q p α (2 ^ f) (1 / 4)
  solves : SolvesUpTo V (SIVP N (2 ^ f)) (askedSize N q)

@[fields] instance : Enc (ThreeAt G) := ⟨fun z => enc (UnaryNumber.mk z.N, UnaryNumber.mk z.k, z.q, UnaryNumber.mk z.p)⟩

instance (z : ThreeAt G) : NeZero z.q := ⟨by have := z.range.modulus.1; omega⟩

/-- The sentence before Lemma 19.3, for the solver of Lemma 19.3: a circuit with three copies of the given one. -/
theorem exists_threeCopies [Gates.Kitted G] :
    ∃ᵈ (s : Machine.Source) (s' : Machine.Source) (e : ℕ), ThreeCopies G (2 ^ 8) ⟨s.plain, s'.plain, e⟩ := by
  obtain ⟨_, _⟩ := Gates.Kitted.exists_letters (G := G)
  let _ := HMode.all.gates G
  let _ := Phase.none
  let Γ := Ctx.given fun z : ThreeAt G => ((unary z.N, z.k, z.q, unary z.p), unary z.V.inputQubits,
    unary z.V.outputQubits)
  have input : Poly Γ _ := .given
  have hN : PolyU Γ fun z => z.N := PolyU.of_unary input.fst.fst
  have hk : PolyU Γ fun z => z.k := .of_bd input.fst.snd.fst (hN.bd.of_le (·.range.dim_le))
  have hp : PolyU Γ fun z => z.p := PolyU.of_unary input.fst.snd.snd.snd
  obtain ⟨_, _, solver, fixed⟩ :=
    (thrice_solve (ι := ThreeAt G) (·.range) fun z => qarySize_le_pow (mod_cast z.range.rank)).exists_units
    (sampleSize.polyU (ThreeAt.polyU_k .self) (ThreeAt.polyU_N .self) (ThreeAt.poly_q .self) (ThreeAt.polyU_p .self))
  obtain ⟨s, s', e, builds⟩ :=
    solver.exists_makers trivial (g := fun z => (unary z.N, z.k, z.q, unary z.p)) (V := (·.V))
    (·.solves.1) (·.solves.solver _) ((hN.mk (by poly)).of_enc fun _ => rfl) (Universal.OnFixed ·.steps)
    fun w => (fixed w).template
  refine ⟨s, s', e, fun N k q p α γ range V hV => ?_⟩
  have factor_eq : (2 : ℝ) ^ logb 2 γ = γ := two_rpow_logb (one_pos.trans_le range.reals.2.1)
  exact builds ⟨N, k, q, p, α, logb 2 γ, V, factor_eq.symm ▸ range, factor_eq.symm ▸ hV⟩ 3 (by simp)

/-! ## Theorem 20.1 -/

/-- A situation `z` with the number `p z` of digits in unary. -/
abbrev WithDigits {α : Type} (p : α → ℕ) : Type := {z : α × UnaryNumber // z.2.n = p z.1}

theorem WithDigits.polyU_digits {α : Type} [Enc α] {p : α → ℕ} : PolyU (.of (WithDigits p)) fun z => p z.1.1 :=
  Poly.self.val.snd.congr fun z => congrArg UnaryNumber.mk z.2

theorem WithDigits.poly_mk {α : Type} [Enc α] {p : α → ℕ} {Γ : Ctx} {z : Γ.ι → WithDigits p}
    (h : Poly Γ fun i => (z i).1.1) (hp : Poly Γ fun i => unary (p (z i).1.1)) : Poly Γ z :=
  (h.mk ((PolyU.of_unary hp).congr (a' := fun i => (z i).1.2) fun i => congrArg UnaryNumber.mk (z i).2.symm)).of_enc
    fun _ => rfl

variable {κ : ℕ}

section
variable [Letters G] [Gates.Equipped G] [HMode] [Phase] [Among] [Hosts G] [Circuits] [Circuits.Built] [HSlot.Listed]
  [Fact HMode.allow] (env : Among.ok (Letters.env G))
include env

theorem exists_attCircuit (hκ : 2 ≤ κ) :
    ∃ᵈ (s : Machine.Source) (s' : Machine.Source) (e : ℕ), ∀ (z : AttAt G κ) (Q : ℝ),
    (z.a.k ^ cRed κ : ℕ) ≤ Q →
    Makers.Build ⟨s.plain, s'.plain, e⟩ (unary z.a.k, unary z.p, z.a.k, z.a.m, z.a.q, z.a.α, z.a.δ, z.n) z.V
      (viaSivpCircuit z.p (FromRank (ranksSetup κ) cB κ (1 / κ) z.a z.n z.N z.p (attFactor κ z.n z.a.k z.a.q z.a.α)))
      Q z.a.k z.N z.a.q z.p z.a.α := by
  let ι := WithDigits (AttAt.p (G := G) (κ := κ))
  have par : Poly (.of ι) fun z => (UnaryNumber.mk z.1.1.a.k, z.1.1.a.q, z.1.1.a.α, UnaryNumber.mk z.1.1.n,
      UnaryNumber.mk z.1.1.N) :=
    Poly.self.val.fst.of_enc fun _ => rfl
  have hg := poly_attFactor κ (PolyU.toPoly par.fst) par.snd.fst par.snd.snd.fst (PolyU.toPoly par.snd.snd.snd.fst)
    (·.1.1.range.valid.1) (·.1.1.range.valid.2.2.1)
  obtain ⟨_, _, solver⟩ :=
    (viaSivp_att hκ (a := fun z : ι => z.1.1.a) par.fst par.snd.fst hg
    par.snd.snd.snd.fst par.snd.snd.snd.snd (·.1.1.range) (·.1.1.rank) (·.1.1.digits)).toBox
    (sampleSize.polyU par.fst par.snd.snd.snd.snd par.snd.fst WithDigits.polyU_digits)
  let Γ := Ctx.given fun w : ι => let z := w.1.1
    ((unary z.a.k, unary z.p, z.a.k, z.a.m, z.a.q, z.a.α, z.a.δ, z.n), unary z.V.inputQubits, unary z.V.outputQubits)
  have input : Poly Γ _ := .given
  have given : Poly Γ fun z => (z.1.1.a.q, z.1.1.a.α, z.1.1.a.δ, z.1.1.n) := input.fst.snd.snd.snd.snd
  have big (z : AttAt G κ) := z.range.big hκ
  have rate (z : AttAt G κ) : 0 < z.a.α ∧ z.a.α < 1 := by
    obtain ⟨-, -, -, pos, lt, -⟩ := z.range.valid
    exact ⟨pos, lt⟩
  have hk : PolyU Γ fun z => z.1.1.a.k := PolyU.of_unary input.fst.fst
  have hn : PolyU Γ fun z => z.1.1.n :=
    .of_bd given.snd.snd.snd ((hk.bd.pow (κ + 3)).of_le fun z => (big z.1.1).rank_le_pow)
  have hN : PolyU Γ fun z => z.1.1.N :=
    polyU_ceil_rankStar hk ((hk.un_pow (κ + 1)).un_mul (.const (UnaryNumber.mk 2))) given.fst given.snd.fst
      (fun _ => NeZero.pos _) (rate ·.1.1) (·.1.1.rank) fun z => z.1.1.rank ▸ (big z.1.1).ceil_le_pow
  obtain ⟨s, s', e, builds⟩ :=
    solver.exists_makers env (V := (·.1.1.V)) (·.1.1.solves.1) (·.1.1.solves.solver _)
    (WithDigits.poly_mk ((hk.mk (given.fst.mk (given.snd.fst.mk (hn.mk hN)))).of_enc fun _ => rfl) input.fst.snd.fst)
  exact ⟨s, s', e, fun z => builds ⟨(z, ⟨z.p⟩), rfl⟩⟩

theorem exists_lweCircuit (hκ : 2 ≤ κ) :
    ∃ᵈ (s : Machine.Source) (s' : Machine.Source) (e : ℕ), ∀ (z : LweToLwe G κ) (Q : ℝ),
    (z.a.k ^ cRanks κ : ℕ) ≤ Q →
      Makers.Build ⟨s.plain, s'.plain, e⟩ (unary z.a.k, unary z.p, z.a, z.n, z.k', z.q', z.α') z.V
        (viaSivpCircuit z.p (Padded (ranksSetup (5 * κ) κ) cB κ (3 / (5 * κ)) z.a z.k' z.q' z.α' z.N z.p
          (lweDim κ z.a z.k' z.q' z.α' - z.k'))) Q z.k' z.N z.q' z.p z.α' := by
  let ι := WithDigits (LweToLwe.p (G := G) (κ := κ))
  have big (z : LweToLwe G κ) := (z.range.toRed hκ).big hκ
  have dim_le (z : LweToLwe G κ) : lweDim κ z.a z.k' z.q' z.α' ≤ z.N :=
    ((big z).lwe_invertRange z.range' z.level z.rank z.digits).dim_le
  have rank_le (z : LweToLwe G κ) : z.N ≤ z.a.k ^ (κ + 1) * (10 * κ) :=
    (big z).lwe_rank_le_pow z.range' z.level z.rank
  have par : Poly (.of ι) fun z => (LweAt.mk z.1.1.a z.1.1.N, z.1.1.k', z.1.1.q', z.1.1.α') :=
    Poly.self.val.fst.of_enc fun _ => rfl
  have samples : PolyU (.of ι) fun z => z.1.1.N := LweAt.polyU_n par.fst
  have dim : PolyU (.of ι) fun z => z.1.1.k' :=
    .of_bd par.snd.fst (samples.bd.of_le fun z => le_lweDim.trans (dim_le z.1.1))
  have further := polyU_further hκ (LweAt.poly_a par.fst) (·.1.1.range.toRed hκ) samples
    par.snd.fst par.snd.snd.fst par.snd.snd.snd (·.1.1.range') (·.1.1.level) (·.1.1.rank) (·.1.1.digits)
  obtain ⟨_, _, solver⟩ :=
    (viaSivp_lwe hκ (a := fun z : ι => z.1.1.a) par.fst par.snd.snd.fst further
    (·.1.1.level) (·.1.1.range) (·.1.1.range') (·.1.1.rank) (·.1.1.digits)).toBox
    (sampleSize.polyU dim samples par.snd.snd.fst WithDigits.polyU_digits)
  let Γ := Ctx.given fun w : ι => let z := w.1.1
    ((unary z.a.k, unary z.p, z.a, z.n, z.k', z.q', z.α'), unary z.V.inputQubits, unary z.V.outputQubits)
  have input : Poly Γ _ := .given
  have hk : PolyU Γ fun z => z.1.1.a.k := PolyU.of_unary input.fst.fst
  have ha : Poly Γ fun z => z.1.1.a := input.fst.snd.snd.fst
  have target : Poly Γ fun z => (z.1.1.k', z.1.1.q', z.1.1.α') := input.fst.snd.snd.snd.snd
  have bound : PolyU Γ fun z => z.1.1.a.k ^ (κ + 1) * (10 * κ) :=
    (hk.un_pow (κ + 1)).un_mul (.const (UnaryNumber.mk (10 * κ)))
  have hd : PolyU Γ fun z => lweDim κ z.1.1.a z.1.1.k' z.1.1.q' z.1.1.α' :=
    .of_bd (poly_lweDim κ ha target.fst target.snd.fst target.snd.snd (big ·.1.1 |>.lower) (·.1.1.range'.modulus))
      (bound.bd.of_le fun z => (dim_le z.1.1).trans (rank_le z.1.1))
  have hN : PolyU Γ fun z => z.1.1.N := polyU_ceil_rankStar hd bound target.snd.fst target.snd.snd
    (fun _ => NeZero.pos _) (·.1.1.range'.rate) (·.1.1.rank) (rank_le ·.1.1)
  have known := poly_at_ranks hκ hk ha (·.1.1.range.toRed hκ) hN input.snd.fst (·.1.1.broken)
  obtain ⟨s, s', e, builds⟩ :=
    solver.exists_makers env (V := (·.1.1.V)) (·.1.1.broken.wf) (·.1.1.broken.by _)
    (WithDigits.poly_mk ((known.mk target).of_enc fun _ => rfl) input.fst.snd.fst)
  exact ⟨s, s', e, fun z => builds ⟨(z, ⟨z.p⟩), rfl⟩⟩

end

/-- The solvers of Theorem 20.1 (b) and (c) as circuits, for `K ≤ κ` and `ε ≥ 1/κ`. -/
theorem exists_ranksCircuits {τ₀} (words : Words G τ₀) (hκ : 2 ≤ κ) :
    ∃ᵈ (s₂ : Machine.Source) (s₂' : Machine.Source) (e₂ : ℕ) (s₃ : Machine.Source) (s₃' : Machine.Source) (e₃ : ℕ),
      ∀ K ε : ℝ, 1 ≤ K → K ≤ κ → 1 / κ ≤ ε → ∀ C, cRanks κ ≤ C →
      let _ : Circuits := ⟨τ₀, .of G⟩
      RanksCircuits G (ranksSetup κ) cB κ (1 / κ) (ranksSetup (5 * κ) κ) κ (3 / (5 * κ)) 256 K ε C
        ⟨s₂.plain, s₂'.plain, e₂⟩ ⟨s₃.plain, s₃'.plain, e₃⟩ := by
  obtain ⟨_, _, W, worded⟩ := words
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  let among := Among.only (Letters.env G)
  let circuits : Circuits := ⟨τ₀, .of G⟩
  have built := Circuits.built_over worded rfl
  have tests : Fact HMode.allow := ⟨trivial⟩
  obtain ⟨s₂, s₂', e₂, att⟩ := exists_attCircuit G rfl hκ
  obtain ⟨s₃, s₃', e₃, lwe⟩ := exists_lweCircuit G rfl hκ
  refine ⟨s₂, s₂', e₂, s₃, s₃', e₃, fun K ε hK le hε C hC => ?_⟩
  have lower {a : LweArgs} {n} (H : a.InRanks K C n) : a.InRanks K (cRanks κ) n := H.mono hK le_rfl hC
  have pow_le {a : LweArgs} {n} (H : a.InRanks K C n) : a.k ^ cRanks κ ≤ a.k ^ C := Nat.pow_le_pow_right H.valid.1 hC
  exact ⟨fun a n V H hV p hp => att (.of hK le hε (lower H) (hV.mono (.refl _) (pow_le H)) hp) _
      (mod_cast (lower H).pow_cRed_le.trans (pow_le H)),
    fun a n k' q' α' H T => ⟨_, (lower H).lwe_rank_le hκ hK le hε T,
      fun V hV p hp => lwe (.of hK le hε (lower H) T hV hp) _ (mod_cast pow_le H)⟩⟩

variable [Gates.Turned G]

/-- P03 Theorem 20.1: all programs, for `K ≤ κ` and `ε ≥ 1/κ`. -/
theorem exists_ranksAndCircuits (hκ : 2 ≤ κ) :
    ∃ᵈ (s₁ : MadeA) (s₁' : MadeM) (e₁ : ℕ) (s₂ : MadeA) (s₂' : MadeM) (e₂ : ℕ) (s₃ : MadeA) (s₃' : MadeM) (e₃ : ℕ)
      (t₂ : Machine.Source) (t₂' : Machine.Source) (d₂ : ℕ) (t₃ : Machine.Source) (t₃' : Machine.Source) (d₃ : ℕ),
      ∀ K ε : ℝ, 1 ≤ K → K ≤ κ → 1 / κ ≤ ε → ∀ C, cRanks κ ≤ C →
        RanksAndCircuits G 256 K ε C (.made s₁ s₁' e₁) (.made s₂ s₂' e₂) (.made s₃ s₃' e₃)
          ⟨t₂.plain, t₂'.plain, d₂⟩ ⟨t₃.plain, t₃'.plain, d₃⟩ := by
  obtain ⟨τ₀, words⟩ := exists_words G
  obtain ⟨s₁, s₁', e₁, s₂, s₂', e₂, s₃, s₃', e₃, ranks⟩ := exists_ranks G words hκ
  obtain ⟨t₂, t₂', d₂, t₃, t₃', d₃, circuits⟩ := exists_ranksCircuits G words hκ
  exact ⟨s₁, s₁', e₁, s₂, s₂', e₂, s₃, s₃', e₃, t₂, t₂', d₂, t₃, t₃', d₃, fun K ε hK le hε C hC =>
    .of_ranks hκ le hε (.of_padded hκ le hε (.of_words words (ranks K ε hK le hε C hC) (circuits K ε hK le hε C hC)))⟩

end QL.P03
