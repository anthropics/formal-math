/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Qubits
public import QL.P01.Ideal.Long
import QL.P01.Part1.Machine.Circuits
import QL.P01.LongCircuits.Draws
import QL.P01.Sieve.Group.Params

/-! # The number of qubits of the Las Vegas algorithms of Parts 1 and 4 (Definition A.8)

The calls are on lattices of rank at most that of the input, with data of `poly(β)` bits; Lemma 5.1 (c) bounds the
circuits that answer them. -/

public section

namespace QL.IntLat

open Alg Long Sieve Sampler

section
variable {Γ : Ctx} {n β B : Γ.ι → ℕ} (hβ : Above Γ β) (hn : PBd Γ n) (pos : ∀ i, 1 ≤ n i) (hB : PBd Γ B)
include hβ hn pos hB

/-- Lemma 5.1 (c), with `147` for `145`, for circuits of size `N(r, R) (b + 2)^c` with `b ≤ poly(β)`. -/
private theorem exists_size_le : ∃ᵈ d : ℕ, ∀ c, ∀ C ≥ d * (c + 80), ∀ i {r b : ℕ} {R : ℚ}, 1 ≤ r → r ≤ n i + 1 →
    2 ≤ R → R ≤ 147 * n i ^ 2 → b ≤ B i → parN r R * (b + 2 : ℝ) ^ c ≤ TT C (n i) (β i) := by
  obtain ⟨d, power⟩ := hβ.power _ ((hB.add (.const 2)).add ((PBd.const 8).mul hn))
  refine ⟨d, fun c C le i r b R hr rank hR norm bits => ?_⟩
  have rank_le : 8 * n i ≤ β i ^ d := le_of_add_le_right (power i)
  have bits_le : b + 2 ≤ β i ^ d := (Nat.add_le_add_right bits 2).trans (le_of_add_le_left (power i))
  have one_le : 1 ≤ β i := Nat.pos_of_ne_zero fun zero => by
    rw [zero] at bits_le
    cases d <;> simp at bits_le
  have copies := parN_add_one_le_TT rank_le hr (parN_le_of_le hr hR (pos i) rank norm)
  calc parN r R * (b + 2 : ℝ) ^ c ≤ TT 80 (n i) (β i ^ d) * (β i ^ d : ℕ) ^ c := by
        gcongr
        · unfold TT
          positivity
        · linarith
        · exact_mod_cast bits_le
    _ = front (n i) * β i ^ (d * (c + 80)) := by
        rw [TT]
        push_cast
        ring
    _ ≤ TT C (n i) (β i) := by
        rw [TT]
        gcongr
        exact_mod_cast one_le

/-- Valid calls of Proposition 7.3 on lattices of rank at most `n`. -/
private theorem exists_drawWithin : ∃ᵈ d : ℕ, ∀ c, ∀ C ≥ d * (c + 80), ∀ i (q : Draw),
    q.Valid ∧ q.m ≤ n i ∧ leafCount q ≤ B i → DrawWithin c (TT C (n i) (β i)) q := by
  obtain ⟨d, size⟩ := exists_size_le hβ hn pos hB
  refine ⟨d, fun c C le i q ⟨valid, rank, short⟩ => ⟨valid.pos, valid.isDraw, ?_⟩⟩
  have one_le : (1 : ℚ) ≤ q.m ^ 2 := one_le_pow₀ (mod_cast valid.pos)
  have square : (q.m ^ 2 : ℚ) ≤ n i ^ 2 := by gcongr
  exact size c C le i q.m.succ_pos (by omega) (by linarith) (by linarith) short

end

private theorem measurable_le (q y) (h : measurable q y) : drawAns 3 q y := h.leafCount_le le_rfl

/-- The calls of Corollary 5.3 in Theorem 1.1 have data of `poly(β)` bits. -/
private theorem exists_short_summands {Γ : Ctx} {m : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ}
    {P : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ → Prop} (hm : PolyU Γ m) (hG : Poly Γ G) (small : Small Γ _ P) :
    Γ.Bdd fun i B => ∀ X, P i X → leafCount (summandsQuery (G i) X (1 / 2)) ≤ B := by
  have query : Poly (Γ.ext _ P) fun p => summandsQuery (G p.1) p.2.1 (1 / 2) :=
    poly_summandsQuery hm.weaken hG.weaken .var (.const _)
  exact query.leafCount.of_ext small

private theorem asks_frame {m : ℕ} {G : Matrix (Fin m) (Fin m) ℤ} {ok : Draw → Prop} {ok' : UnitsQuery → Prop}
    (dual : (prepare G).Asks measurable ok)
    (units : ∀ X, (prepare G).Out measurable X → ok' (summandsQuery G X (1 / 2))) :
    (frame G).Asks (measurable.add ⊤) (Sum.elim ok ok') :=
  .bind (by exact .inl dual) fun X out => .subst (ans := ⊤) (ok := ok') (fun _ _ _ => trivial)
    (.retry ((Asks.ask (S := unitsSig) (units X (out_inl.1 out :))).bind fun _ _ => .step))
    fun _ valid => .ask (S := drawSig ⊞ unitsSig) valid

/-- The calls of Theorem 1.4 (a). -/
private theorem exists_asks_prepare {Γ : Ctx} {m β : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ}
    (hβ : Above Γ β) (hm : PolyU Γ m) (hG : Poly Γ G) (pos : ∀ i, 1 ≤ m i) (form : ∀ i, Matrix.PosDef (G i)) :
    ∃ᵈ d : ℕ, ∀ c, ∀ C ≥ d * (c + 80), ∀ i, (prepare (G i)).Asks measurable (DrawWithin c (TT C (m i) (β i))) := by
  obtain ⟨_, h, draws⟩ := (prepare_spec.steps (even := false) (c := 3) hm hG pos form (.of_poly hG)).asks
  obtain ⟨d, within⟩ := exists_drawWithin hβ hm.bd pos h
  refine ⟨d, fun c C le i q asked => within c C le i q ?_⟩
  have round := prepare_spec.asks (pos i) q (asked.mono fun _ _ _ => trivial)
  refine ⟨round.valid (pos i) (form i), ?_, draws i q (asked.mono measurable_le)⟩
  obtain ⟨_, -, -, -, rfl⟩ := round
  exact le_rfl

/-- Theorems 1.1 and 1.4 (a), Corollary 1.5 (a). -/
theorem exists_qubits : ∃ᵈ d : ℕ, ∀ c c', ∀ C ≥ d * (c + c' + 80), RotationQubits c c' C ∧ DualQubits c C := by
  obtain ⟨o, given, -⟩ := Program.opens_written fun x : Forms => x.1.2
  have hG := (Poly.given (x := fun x : Forms => x.1.2)).le given
  have hm := hG.enum_of_matrix.un
  have steps := prepare_spec.steps (even := false) (c := 3) hm hG (·.1.1.2.1) (·.1.1.2.2) (.of_poly hG)
  obtain ⟨_, bound, units⟩ := exists_short_summands hm hG steps.small
  obtain ⟨d₁, dual⟩ := exists_asks_prepare o.above hm hG (·.1.1.2.1) (·.1.1.2.2)
  obtain ⟨d₂, size⟩ := exists_size_le o.above hm.bd (·.1.1.2.1) bound
  refine ⟨max d₁ d₂, fun c c' C le => ?_⟩
  have enough {d a} (hd : d ≤ max d₁ d₂) (ha : a ≤ c + c') : C ≥ d * (a + 80) :=
    (Nat.mul_le_mul hd (by omega)).trans le
  replace dual := dual c C (enough (by omega) (by omega))
  refine ⟨fun m hm G rot _ input ⟨rfl, gives⟩ => ?_, fun m hm G form _ input ⟨rfl, gives⟩ =>
    dual ⟨(⟨⟨m, G⟩, hm, form⟩, input), rfl, gives⟩⟩
  have form := IsRotation.isForm rot
  let x : Program.WrittenInput fun x : Forms => x.1.2 := ⟨(⟨⟨m, G⟩, hm, form⟩, input), rfl, gives⟩
  refine asks_frame (dual x) fun X out => ?_
  have valid := (summands_spec hm form (prepare_spec.sure hm X (out.mono fun _ _ _ => trivial)) one_half_pos
    one_half_lt_one).valid
  have one_le : (1 : ℚ) ≤ m ^ 2 := one_le_pow₀ (mod_cast hm)
  have norm : (144 * m ^ 2 : ℚ) ≤ 147 * m ^ 2 := by linarith
  exact ⟨hm, form, valid.two_le, valid.short, valid.eps_pos, valid.eps_lt,
    size c' C (enough (by omega) (by omega)) x hm m.le_succ valid.two_le norm (units x X (out.mono measurable_le))⟩

end QL.IntLat

namespace QL.NumberFields

open Alg Sampler Module IntLat

/-- If the samples are short, so are the answers of Proposition 30.1. -/
private theorem exists_sure_texts : ∃ᵈ c : ℕ, ∀ x, (Part1.texts false x).Sure (drawAns 3) (part1Bits c x) := by
  have input : Poly (.asked shapeSig shapeTask.Valid) fun q => q.1 := ⟨.inp, .sz⟩
  obtain ⟨_, hm, small⟩ := (short_dual_vectors.2.2 (c := 3) input).small
  obtain ⟨d, short⟩ := hm.exists_lt
  refine ⟨Nat.pair 3 (d.1.pair d.2), ?_⟩
  rintro (q | q | q) a out
  · exact sure_texts false (.inl q) a (out.mono fun _ _ _ => trivial)
  · have short : drawAns 3 q a := out
    simpa [part1Bits, AllowedAnswers.add] using short
  · obtain ⟨_, _, out⟩ := out
    simp only [part1Bits, Nat.unpair_pair]
    refine fun valid => ⟨short_dual_vectors.1.sure q valid a (out.mono fun _ _ _ => trivial), ?_⟩
    simpa only [Nat.unpair_pair] using (small ⟨q, valid⟩ a out).trans_lt (short ⟨q, valid⟩)

/-- The algorithms of Propositions 7.5 and 30.1 ask for samples from lattices of rank at most `n`, with short data. -/
private theorem exists_asks_texts : ∃ᵈ (a : ℕ) (d : ℕ), ∀ n x, Part1.Ok n x →
    (Part1.texts false x).Asks (drawAns 3) fun q =>
      q.Valid ∧ q.m ≤ n ∧ leafCount q ≤ 2 ^ a * ((InterfaceCode.q x).size + 1) ^ d := by
  have form : Poly (.asked dualSig fun q => 1 ≤ q.1 ∧ Matrix.PosDef q.2) fun q => (UnaryNumber.mk q.1.1, q.1.2) :=
    ⟨.inp, .sz⟩
  have input : Poly (.asked shapeSig shapeTask.Valid) fun q => q.1 := ⟨.inp, .sz⟩
  obtain ⟨_, h₁, dual⟩ := (dual_spec.steps (even := false) (c := 3) form.fst form.snd (·.2.1) (·.2.2)
    (.const (1 / 2 : ℚ)) (.of_poly form.snd)).asks
  obtain ⟨_, h₂, shape⟩ := (short_dual_vectors.2.2 (c := 3) input).asks
  obtain ⟨d₁, le₁⟩ := h₁.exists_lt
  obtain ⟨d₂, le₂⟩ := h₂.exists_lt
  refine ⟨max d₁.1 d₂.1, max (max d₁.2 d₂.2) 1, fun n x ok => ?_⟩
  have more {s k l : ℕ} (part : s ≤ (InterfaceCode.q x).size) (factor : k ≤ max d₁.1 d₂.1)
      (le : l ≤ max (max d₁.2 d₂.2) 1) :
      2 ^ k * (s + 1) ^ l ≤ 2 ^ max d₁.1 d₂.1 * ((InterfaceCode.q x).size + 1) ^ max (max d₁.2 d₂.2) 1 := by
    gcongr
    all_goals omega
  have tail {u v : BinaryTree} : v.size ≤ (u ⫶ v).size := by simp only [BinaryTree.size]; omega
  obtain q | q | q := x
  · obtain ⟨pos, rank, form⟩ := ok
    refine Asks.tick.bind fun _ _ y asked => ?_
    have round := dual_spec.asks pos y (asked.mono fun _ _ _ => trivial)
    refine ⟨round.valid pos form, ?_,
      ((dual ⟨q, pos, form⟩ y asked).trans (le₁ _).le).trans (more ?_ (by omega) (by omega))⟩
    · obtain ⟨_, -, -, -, rfl⟩ := round
      exact rank
    · exact tail
  · refine .ask ⟨ok.1, ok.2.1, le_trans ?_ (more (s := leafCount q) (k := 0) (l := 1) ?_ (by omega) (by omega))⟩
    · simp
    · exact tail.trans tail
  · refine Asks.tick.bind fun _ _ y asked => ?_
    obtain ⟨rfl, valid⟩ := (short_dual_vectors.2.1 q ok.1).asks y (asked.mono fun _ _ _ => trivial)
    exact ⟨valid, ok.2.1,
      ((shape ⟨q, ok.1⟩ _ asked).trans (le₂ _).le).trans (more (tail.trans tail) (by omega) (by omega))⟩

/-- Proof of Theorem 26.3: the executions are on lattices of rank at most `n`, with data of `poly(β)` bits. -/
private theorem exists_asks_draws {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {t : ∀ i, Alg Part1 (α i)} {n : Γ.ι → ℕ}
    (feas : ∀ c, Feas Γ (fun _ => part1Bits c) t) (ok : ∀ i, (t i).Asks part1Ans (Part1.Ok (n i))) :
    ∃ B, PBd Γ B ∧ ∀ i, ((t i).subst (Part1.texts false)).Asks (drawAns 3) fun q =>
      q.Valid ∧ q.m ≤ n i ∧ leafCount q ≤ B i := by
  obtain ⟨c, sure⟩ := exists_sure_texts
  obtain ⟨a, d, asks⟩ := exists_asks_texts
  obtain ⟨K, hK, short⟩ := (feas c).asks
  refine ⟨_, ((PBd.const 2).pow a).mul ((hK.add (.const 1)).pow d), fun i => .subst sure
    (ok := fun x => Part1.Ok (n i) x ∧ (InterfaceCode.q x).size ≤ K i)
    (fun x asked => ⟨ok i x (asked.mono part1Bits_le), short i x asked⟩) fun x ⟨valid, size⟩ => ?_⟩
  exact (asks _ x valid).mono fun q ⟨valid, rank, few⟩ => ⟨valid, rank, few.trans (by gcongr)⟩

private theorem exists_within {ι : Type} {F : ι → FieldInp} {ρ α : ι → Type} [∀ i, Enc (ρ i)] [∀ i, Enc (α i)]
    {rest : ∀ i, ρ i} {t : ∀ i, Alg Part1 (α i)}
    (feas : ∀ c, Feas (.given fun i => ((F i).x, rest i)) (fun _ => part1Bits c) t)
    (ok : ∀ i, (t i).Asks part1Ans (Part1.Ok (F i).n)) :
    ∃ᵈ d : ℕ, ∀ c, ∀ C ≥ d * (c + 80), ∀ i, (F i).FewQubits c C (rest i) (t i) := by
  obtain ⟨_, hB, asks⟩ := exists_asks_draws feas ok
  obtain ⟨o, given, -⟩ := Program.opens_written fun i => ((F i).x, rest i)
  obtain ⟨d, within⟩ := exists_drawWithin o.above ((degree_of_tables F rest).bd.le given)
    (fun _ => finrank_pos) (hB.le given)
  have ranks i : OnRanks (F i).n (t i) := by
    refine ⟨?_, fun q asked => (asks i q (asked.mono measurable_le)).2.1⟩
    rintro _ asked q rfl
    exact (ok i _ (asked.mono (sure_texts false))).2.1
  exact ⟨d, fun c C le i => ⟨ranks i, fun _ input ⟨rfl, gives⟩ q asked =>
    within c C le ⟨(i, input), rfl, gives⟩ q (asks i q (asked.mono measurable_le))⟩⟩

/-- Theorem 26.3, Propositions 30.5 and 30.6 (a), for the fields for which `C₂` is as in Lemma 29.11. -/
theorem exists_idealQubits (C₂ : ℕ) (hC : 1 ≤ C₂) : ∃ᵈ d : ℕ, ∀ c, ∀ C ≥ d * (c + 80), ∀ 𝒦 : Fields,
    (∀ (K : Type) [Field K] [NumberField K] [GaloisOverReal K], 𝒦 K → deviating C₂ K) → IdealQubits 𝒦 C₂ c C := by
  obtain ⟨_, prepared, -, o, hB⟩ := read_idealInp (C₂ := C₂)
  obtain ⟨_, prepared', -, o', hB'⟩ := read_subInp (C₂ := C₂)
  obtain ⟨_, prepared'', -, o'', hB'', hε⟩ := read_auxInp (C₂ := C₂)
  have ne (p : IdealInp C₂) : spanIdeal (p.rows p.B) ≠ 0 := p.basis.basisIn.spanIdeal_ne_zero
  obtain ⟨d₀, forms⟩ := exists_within
    (fun _ => (feas_integralForm hC o.enum o.one o.n.bd hB ne).le prepared) fun p => integralForm_asks hC (ne p)
  obtain ⟨d₁, vectors⟩ := exists_within
    (fun _ => (feas_shortVectors hC o.enum o.one o.n.bd hB (·.isSubBasis)).le prepared)
    fun p => shortVectors_asks hC p.basis.basisIn
  obtain ⟨d₂, subfields⟩ := exists_within
    (fun _ => (feas_shortVectors hC o'.enum o'.one o'.n.bd hB' (·.basis)).le prepared')
    fun p => have ⟨_, _, _, _, _, basis⟩ := p.basis; shortVectors_asks hC basis
  obtain ⟨d₃, aux⟩ := exists_within
    (fun _ => (feas_idealAux o''.one hB'' hε hC o''.enum o''.n.bd (·.isSubBasis)).le prepared'')
    fun p => idealAux_asks p.basis hC
  refine ⟨max (max d₀ d₁) (max d₂ d₃), fun c C le 𝒦 dev => ?_⟩
  have enough {d} (h : d ≤ max (max d₀ d₁) (max d₂ d₃)) : C ≥ d * (c + 80) := (Nat.mul_le_mul_right _ h).trans le
  exact ⟨fun F hF B 𝔪 basis => spanIdeal_eq basis ▸ forms c C (enough (by omega)) ⟨F, B, 𝔪, basis, dev _ hF _ .refl⟩,
    fun F hF B I basis => vectors c C (enough (by omega)) ⟨F, B, I, basis, dev _ hF _ .refl⟩,
    fun F hF E A B I basis =>
      subfields c C (enough (by omega)) ⟨F, _, A, B, ⟨E, _, inferInstance, _, I, basis⟩, dev _ hF _ .refl⟩,
    fun F hF B ε I basis => aux c C (enough (by omega)) ⟨⟨F, B, I, basis, dev _ hF _ .refl⟩, ε⟩⟩

end QL.NumberFields
