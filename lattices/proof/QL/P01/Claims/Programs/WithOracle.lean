/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.MLWE.Decode
public import QL.P01.Decode.Radius
public import QLStatement.P01.Side.Eleven
import QL.P01.Decode.Trusted
public import QL.Close.Long.Oracle
import QL.P01.Main.ThmC
import QL.P01.Decode.PacedBelow
import QL.Close.Letters.Close
import QL.Text.Alg.Records.Queries
import QL.P01.Claims.Numbers.Radii
import QL.P01.Claims.Quick
import QL.P01.Decode.Lattice.VJ
import QL.P01.Main.Dictionary
import QL.P01.MLWE.Poly
public import QL.Host.Stacks.Plain

/-! # Theorem 11.14, Corollaries 11.15, 11.17, 12.2 and GapSVP (text after Theorem B) for programs with a filtration
oracle -/

public section

namespace QL.ModuleLattices

open Alg Common Real

theorem sol_iff {x : FiltQuery} (hx : x.Valid) {Y} : filtrationProblem.IsSolution x Y ↔ filtAns x Y := by
  have iff {b : Fin x.r → EuclideanSpace ℝ (Fin x.r)} (h : IsGram x.q.G b) :
      IsCanonicalList (spannedLattice b) (Y.map (latOf b)) ↔ Y = filtrationOf x.q.G := by
    rw [lat_eq_latOf, Euclid.isCanonicalList_iff (h.isLat ⊤), ← h.map_filtrationOf]
    exact (List.map_injective_iff.2 h.latOf_injective).eq_iff
  have real := isGram_vecsOf hx.posDef
  refine ⟨fun h => (iff real).1 (h _ real.1), fun h b e => (iff ⟨e, ?_⟩).2 h⟩
  exact Matrix.posDef_gram_iff_linearIndependent.1 (e ▸ real.1 ▸ Matrix.posDef_gram_of_linearIndependent real.2)

private theorem total : filtrationProblem.Total := fun _ hy => ⟨_, (sol_iff hy.1).2 rfl⟩

section
variable {ι : Type} {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)] {j T : ι → ℕ} {x : ∀ i, α i}

/-- The object `x i` is given; time is polynomial in `j β`. -/
@[reducible] private def widened (j : ι → ℕ) (x : ∀ i, α i) : Ctx :=
  ⟨ι, fun i => enc (x i), fun i => j i * bitSize (x i)⟩

private theorem poly_widened (pos : ∀ i, 1 ≤ j i) : Poly (widened j x) x :=
  ⟨.inp, PBd.sz.of_le fun i => (leafCount_le_length_bitsOf _).trans (Nat.le_mul_of_pos_left _ (pos i))⟩

private theorem pbd_widened : PBd (widened j x) j :=
  PBd.sz.of_le fun _ => Nat.le_mul_of_pos_right _ ((BinaryTree.size_pos _).trans_le (leafCount_le_length_bitsOf _))

/-- A query is sent and a short answer is fetched in polynomial time. -/
private theorem steady_exchange {Γ : Ctx} {M : Γ.ι → ℕ∞} {f : Γ.ι → ∀ y, filtSig.Answer y} {y : Γ.ι → FiltQuery}
    (query : Poly Γ y) (size : PBd Γ fun i => leafCount (sending (f i) (y i))) :
    Steady Γ (fun _ => []) (fun _ => 0) M (fun i => Letter.replies (sending (f i))) (fun _ q => q.isRight)
      (fun _ _ => 0)
      (fun i => (Letter.labeled (O := SentChain) (y i)).bind fun o => .pure ((o.getD []).map (listSpan ℤ)))
      (fun i => (sending (f i) (y i)).map (listSpan ℤ)) fun _ => 0 :=
  (Letter.steady_labeled query (.of_bd size) (.of_bd size)).bindSmall (c' := fun _ => 0)
    ((size.add (.const 5)).of_le fun _ => by simp [leafCount, BinaryTree.size]; omega)
    fun answer => .course (c := fun _ => 0) (.pure ((answer.option_getD .nil).list_map
      (poly_listSpan (.fin query.un_filtQuery_r.weaken.weaken) .var)))

/-- The text with its exchanges, for oracles `f i` that give the canonical filtrations of the lattices asked. -/
private theorem steady_hearing {Γ : Ctx} {T : Γ.ι → ℕ} {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {t : ∀ i, Alg filtSig (γ i)}
    {f : Γ.ι → ∀ y, filtSig.Answer y} {a : ∀ i, γ i} (h : Paced Γ (fun _ => []) T (fun i => T i) (fun _ => filtAns) t)
    (out : ∀ i, (t i).Out filtAns (a i)) (valid : ∀ i, (t i).Asks filtAns (·.Valid))
    (same : ∀ i y, (t i).Asked filtAns y → f i y = filtrationOf y.q.G) :
    Steady Γ (fun _ => []) T (fun i => T i) (fun i => Letter.replies (sending (f i))) (fun _ q => q.isRight)
      (fun _ _ => 0) (fun i => (hearing (t i)).subst Letter.labeled) a fun _ => 0 := by
  let Δ := Γ.query (fun _ => filtSig) fun i => (t i).Asked filtAns
  have query : Poly Δ (·.2.1) := .var
  have answers : QL.Small Δ (fun p => filtSig.Answer p.2.1) fun p => filtAns p.2.1 :=
    .filtrationOf (Given.poly_G (FiltQuery.poly_q query)) fun p => (valid _ _ p.2.2).posDef
  have size : PBd Δ fun p => leafCount (sending (f p.1) p.2.1) :=
    have ⟨_, bound, le⟩ := answers.image (f := fun _ => List.map basisRows) (Poly.var.list_map Poly.var.basisRows)
    bound.of_le fun p => le p _ ⟨_, same _ _ p.2.2, rfl⟩
  have exchange := steady_exchange (M := fun p : Δ.ι => T p.1) query size
  have heard i y (asked : (t i).Asked filtAns y) :=
    (exchange.yields ⟨i, y, asked⟩).congr (map_listSpan_basisRows (f i y))
  simp only [hearing, subst_subst]
  refine ⟨h.subst_short exchange.paced (fun _ _ => ⟨rfl, fun _ => rfl⟩) answers
    fun i y asked Y run => ((heard i y asked).sure Y run).trans (same i y asked), fun i => ?_⟩
  exact Yields.subst (ans := filtAns) (ok := (t i).Asked filtAns) (w := fun _ => 0)
    ⟨⟨⟨fun _ o => o.det (out i), fun _ => id⟩, by simpa [Pi.zero_def] using wp_zero⟩, out i⟩
    fun y asked => ⟨_, fun _ => same i y asked ▸ .rfl, heard i y asked⟩

/-- ONE program for all such oracles. -/
private theorem exists_hearing {t : ∀ i, Alg filtSig (γ i)} (one_le : ∀ i, 1 ≤ j i)
    (h : Paced (widened j x) (fun _ => []) T (fun i => T i) (fun _ => filtAns) t)
    (valid : ∀ i, (t i).Asks filtAns (·.Valid)) :
    ∃ᵈ (s : Tape.Source) (c : ℕ), ∀ i (f : ∀ y, filtSig.Answer y),
      (∀ y, (t i).Asked filtAns y → f y = filtrationOf y.q.G) →
      AsksInBits (sending f) s.oracle (x i) (hearing (t i)) ((T i + 1) * (j i * bitSize (x i) + 2) ^ c : ℕ)
        ((t i).Out filtAns) := by
  obtain ⟨n, -, events⟩ := h.events
  have finite i : (t i).wp (.det (fun y : FiltQuery => filtrationOf y.q.G) 1) 1 0 ≤ n i := by
    rw [← Laws.fn_graph]
    exact events i
  choose a out using fun i => exists_out_det one_ne_zero (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (finite i))
  let κ := {p : ι × ∀ y, filtSig.Answer y // ∀ y, (t p.1).Asked filtAns y → p.2 y = filtrationOf y.q.G}
  let sz (p : κ) := j p.1.1 * bitSize (x p.1.1)
  have input : PBd (Tape.bare sz) fun p => leafCount (x p.1.1) :=
    PBd.sz.of_le fun p => (leafCount_le_length_bitsOf _).trans (Nat.le_mul_of_pos_left _ (one_le _))
  let Γ := (Tape.bare sz).ext (fun p => α p.1.1) fun p v => v = x p.1.1
  have loaded : Poly Γ fun p => x p.1.1.1 := Poly.var.congr fun p => p.2.2
  have up : Γ.Le (widened j x) fun p => p.1.1.1 := .of_sz loaded.1 PBd.sz.weaken
  have steady := steady_hearing (Γ := Γ) (f := fun p => p.1.1.2) (a := fun p => a p.1.1.1) (h.le up)
    (fun p => out p.1.1.1) (fun p => valid p.1.1.1) fun p => p.1.2
  obtain ⟨s, c, closed⟩ := exists_asksInBits (I := fun _ : κ => FiltQuery) (O := fun _ => SentChain)
    (F := fun p => sending p.1.2) (t := fun p => hearing (t p.1.1)) (f := fun p => a p.1.1) (T := fun p => T p.1.1)
    steady input
  exact ⟨s, c, fun i f same => (closed ⟨(i, f), same⟩).imp le_rfl fun _ e => e ▸ out i⟩

/-- ONE program for algorithms with a filtration oracle of at most `T (j β)^C` steps whose queries are short. -/
private theorem exists_withOracle {B Q : ι → ℕ} {d : ι → ℕ → ℕ} {t : ∀ i, Alg filtSig (γ i)}
    {ok : ι → FiltQuery → Prop} {good : ∀ i, γ i → Prop}
    (one_le : ∀ i, 1 ≤ j i) (h : Paced (widened j x) (fun _ => []) T (fun i => T i) (fun _ => filtAns) t)
    (le : ∀ i, T i ≤ B i) (pos : ∀ i, 1 ≤ B i)
    (valid : ∀ i, (t i).Asks filtAns fun y => (y.Valid ∧ 1 ≤ y.k) ∧ ok i y)
    (short : QL.Small (widened j x) (fun _ => FiltQuery) fun i y => (t i).Asked filtAns y)
    (count : ∀ i, (t i).wp ((Laws.on filtAns).fn 1) 0 0 ≤ Q i)
    (each : ∀ i m, (t i).wp ((Laws.on filtAns).fn fun y => if y.n = m then 1 else 0) 0 0 ≤ d i m)
    (sure : ∀ i, (t i).Sure filtAns (good i)) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ i,
      WithOracle s.oracle C (j i) (B i * j i ^ C) (x i) (t i) (ok i) (Q i) (d i) (good i) := by
  obtain ⟨s, c, closed⟩ := exists_hearing one_le h fun i y o => (valid i y o).1.1
  obtain ⟨_, hm, bits⟩ := short
  obtain ⟨a, wide⟩ := ((PBd.const 2).mul hm).exists_le
  refine ⟨s, a + c + 1, fun i => ⟨total, fun f sol => ?_⟩⟩
  have same y (o : (t i).Asked filtAns y) : f y = filtrationOf y.q.G :=
    (sol_iff (valid i y o).1.1).1 (sol y (valid i y o).1)
  have base : j i * bitSize (x i) + 2 ≤ j i * (bitSize (x i) + 2) := by nlinarith [one_le i]
  have power {e} (he : e ≤ a + c + 1) : (j i * bitSize (x i) + 2) ^ e ≤ (j i * (bitSize (x i) + 2)) ^ (a + c + 1) :=
    (Nat.pow_le_pow_left base e).trans (Nat.pow_le_pow_right (by omega) he)
  refine ⟨(closed i f same).imp (Nat.cast_le.2 ?_) (sure i), fun l o run => ?_⟩
  · calc (T i + 1) * (j i * bitSize (x i) + 2) ^ c ≤ B i * 2 * (j i * bitSize (x i) + 2) ^ c := by
          gcongr
          linarith [le i, pos i]
      _ ≤ B i * (j i * bitSize (x i) + 2) ^ (c + 1) := by
          rw [pow_succ', mul_assoc]
          gcongr
          omega
      _ ≤ _ := (Nat.mul_le_mul_left _ (power (by omega))).trans_eq (by rw [mul_pow, mul_assoc])
  replace run : (t i).Shown (.queries filtAns) l (some o) := by
    simpa using run.rename (φ := id) (good := ⊤) Display.answers_queries
      (fun y asked _ _ _ call => by simpa using ⟨call.1, fun a ha => (call.2 a ha).trans (same y asked)⟩)
      (by simp [Display.queries]) fun _ _ => trivial
  have paid (p : FiltQuery → ℕ) {n : ℕ} (bound : (t i).wp ((Laws.on filtAns).fn fun y => p y) 0 0 ≤ n) :
      (l.map p).sum ≤ n := by
    refine Nat.cast_le.1 (le_trans (le_of_eq ?_) ((le_self_add.trans run.sum_le_wp).trans bound))
    simp [Function.comp_def]
  have counted m (l : List FiltQuery) : (l.map (·.n)).count m = (l.map fun y => if y.n = m then 1 else 0).sum := by
    induction l <;> simp_all [List.count_cons, add_comm]
  refine ⟨by simpa using paid (fun _ => 1) (by simpa [Pi.one_def] using count i),
    fun m => (counted m l).trans_le (paid _ (by simpa using each i m)), fun y mem => ?_⟩
  have asked := run.asked mem
  exact ⟨(valid i y asked).1, (valid i y asked).2, (length_bitsOf_le y).trans
    ((Nat.mul_le_mul_left 2 (bits i y asked)).trans ((wide i).trans (power (by omega))))⟩

end

theorem WithOracle.imp {α γ : Type} [Enc α] [Enc γ] {P C j T} {x : α} {t : Alg filtSig γ} {ok ok' Q d good good'}
    (h : WithOracle P C j T x t ok Q d good) (queries : ∀ y, ok y → ok' y) (outputs : ∀ y, good y → good' y) :
    WithOracle P C j T x t ok' Q d good' := h.imp_right fun h f sol =>
  (h f sol).imp (·.imp le_rfl outputs) fun asks l o run => (asks l o run).imp_right <| .imp_right fun all y mem =>
    (all y mem).imp_right (.imp_left (queries y))

/-- A larger exponent pays for a constant factor. -/
private theorem WithOracle.mono {α γ : Type} [Enc α] [Enc γ] {P C j T} {x : α} {t : Alg filtSig γ} {ok Q d good}
    (h : WithOracle P C j T x t ok Q d good) (hj : 1 ≤ j) {c T' : ℕ} (le : T ≤ T' * 2 ^ c) :
    WithOracle P (C + c) j T' x t ok Q d good := by
  refine h.imp_right fun h f sol => ?_
  have power : (j * (bitSize x + 2)) ^ C ≤ (j * (bitSize x + 2)) ^ (C + c) :=
    Nat.pow_le_pow_right (by positivity) (by omega)
  refine (h f sol).imp (·.imp (Nat.cast_le.2 ?_) fun _ => id) fun asks l o run => (asks l o run).imp_right <|
    .imp_right fun all y mem => (all y mem).imp_right (.imp_right (·.trans power))
  have two_le : 2 ≤ bitSize x + 2 := Nat.le_add_left ..
  generalize bitSize x + 2 = w at two_le
  calc T * w ^ C ≤ T' * w ^ c * w ^ C := by grw [le, two_le]
    _ = T' * w ^ (C + c) := by ring

/-- Theorem 11.14 (a), for any routine in instruction 6. -/
theorem ModuleLattice.decodes (Λ : ModuleLattice) (t : Fin Λ.r → ℚ) {R : ℚ} {J : ℕ} (hR : 0 < R) (hJ : 1 ≤ J) {reduce}
    (unimodular : Unimodular reduce) :
    (decodeBy Λ.n Λ.query.q t R J reduce).Sure filtAns (Λ.Decodes t √R J) := fun y o => by
  obtain ⟨ζ, hq, hΛ⟩ := Λ.exists_realizes
  have H := hq.decodeData_sqrt hΛ hJ hR
  refine ⟨decodeBy_sure H unimodular y o, fun lt => (decodeBy_list H unimodular ?_ y o).imp fun l h => ⟨h.1, h.2.2⟩⟩
  rwa [← Euclid.ofReal_minNormalizedDet Λ.lattice_ne_bot, ENNReal.ofReal_lt_ofReal_iff
    ((by have := vJ_pos hJ; positivity :
    0 ≤ QL.decodingRatio J * √R).trans_lt lt)]

private theorem valid (Λ : ModuleLattice) : Λ.query.q.Valid Λ.n Λ.k := Λ.query_k ▸ Λ.valid

section
variable {Γ : Ctx} {Λ : Γ.ι → ModuleLattice} (h : Poly Γ fun i => (Λ i).data)
include h

private theorem un_n : PolyU Γ fun i => (Λ i).n :=
  (Poly.filtQuery h).un_filtQuery_n (fun i => (Λ i).valid) fun i => (Λ i).one_le_k

private theorem poly_q : Poly Γ fun i => (Λ i).query.q := FiltQuery.poly_q (Poly.filtQuery h)

end

section

/-- The inputs of Theorem 11.14. -/
private abbrev DecodingInput : Type :=
  {p : Σ Λ : ModuleLattice, (Fin Λ.r → ℚ) × ℚ × ℕ // 0 < p.2.2.1 ∧ 1 ≤ p.2.2.2}

private abbrev decodingCtx : Ctx := widened 1 fun p : DecodingInput => (p.1.1.data, p.1.2)

private theorem poly_decodingInput : Poly decodingCtx fun p => (p.1.1.data, p.1.2) := poly_widened fun _ => le_rfl

private noncomputable abbrev DecodingInput.text (p : DecodingInput) : Alg filtSig (QL.Decoding p.1.1.r) :=
  decode p.1.1.n p.1.1.query.q p.1.2.1 p.1.2.2.1 p.1.2.2.2

private theorem paced_decode : Paced decodingCtx (fun _ => []) (fun p => decodeSteps p.1.1.r p.1.2.2.2)
    (fun p => decodeSteps p.1.1.r p.1.2.2.2) (fun _ => filtAns) (·.text) :=
  have hx := poly_decodingInput
  .decode (un_n hx.fst) (poly_q hx.fst) hx.snd.fst hx.snd.snd.fst hx.snd.snd.snd (fun _ => valid _) (·.2.1) (·.2.2)

/-- A program for a text that asks what Construction 11.13 asks. -/
private theorem exists_asksAsDecode {γ : DecodingInput → Type} [∀ p, Enc (γ p)] {t : ∀ p, Alg filtSig (γ p)}
    (paced : Paced decodingCtx (fun _ => []) (fun p => decodeSteps p.1.1.r p.1.2.2.2)
      (fun p => decodeSteps p.1.1.r p.1.2.2.2) (fun _ => filtAns) t)
    (asks : ∀ p, (t p).Asks filtAns (p.text.Asked filtAns))
    (calls : ∀ p price, (t p).wp ((Laws.on filtAns).fn price) 0 0 ≤ p.text.wp ((Laws.on filtAns).fn price) 0 0) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ p : DecodingInput, WithOracle s.oracle C 1 (2 ^ (p.1.2.2.2 + 1) ^ 2)
      (p.1.1.data, p.1.2) (t p) (IsDecodingQuery p.1.1.n p.1.1.k p.1.2.2.2) (1 + p.1.1.n.log2) 1
      ((t p).Out filtAns) := by
  have hx := poly_decodingInput
  obtain ⟨s, C, closed⟩ := exists_withOracle (Q := fun p : DecodingInput => 1 + p.1.1.n.log2) (d := 1)
    (fun _ => le_rfl) paced (fun _ => decodeSteps_le) (fun _ => Nat.one_le_two_pow)
    (fun p => (asks p).mono fun y asked =>
      have h := decode_asks ((valid p.1.1).decodeData p.2.1 p.2.2) y asked; ⟨⟨h.1, h.2.1⟩, h⟩)
    ((decode_asks_small (un_n hx.fst) (poly_q hx.fst) hx.snd.fst hx.snd.snd.fst hx.snd.snd.snd (fun p => valid _)
      (·.2.1) (·.2.2)).mono asks)
    (fun p => (calls p _).trans ((decode_cost _ _ _ _ _ 1).trans_eq (by push_cast; ring)))
    (fun p m => have ⟨_, degree⟩ := (valid p.1.1).pow_two
      (calls p _).trans ((decode_calls_le_one degree _ _ _ _ _ m).trans_eq (by simp)))
    fun _ _ => id
  exact ⟨s, C, fun p => (closed p).mono (c := 0) le_rfl (by simp)⟩

/-- A program returns the output of Construction 11.13. -/
theorem exists_listDecoder : ∃ᵈ (s : Tape.Source) (C : ℕ),
    ∀ (Λ : ModuleLattice) (t : Fin Λ.r → ℚ) (R : ℚ) (J : ℕ), 0 < R → 1 ≤ J →
      WithOracle s.oracle C 1 (2 ^ (J + 1) ^ 2) (Λ.data, t, R, J) (decode Λ.n Λ.query.q t R J)
        (IsDecodingQuery Λ.n Λ.k J) (1 + Λ.n.log2) 1 ((decode Λ.n Λ.query.q t R J).Out filtAns) :=
  have ⟨s, C, h⟩ := exists_asksAsDecode paced_decode (fun _ _ => id) fun _ _ => le_rfl
  ⟨s, C, fun Λ t R J hR hJ => h ⟨⟨Λ, t, R, J⟩, hR, hJ⟩⟩

/-- The same, with a sublattice returned as its HNF basis. -/
theorem exists_listDecoderInRows : ∃ᵈ (s : Tape.Source) (C : ℕ),
    ∀ (Λ : ModuleLattice) (t : Fin Λ.r → ℚ) (R : ℚ) (J : ℕ), 0 < R → 1 ≤ J →
      WithOracle s.oracle C 1 (2 ^ (J + 1) ^ 2) (Λ.data, t, R, J)
        ((decode Λ.n Λ.query.q t R J).bind fun y => .pure (y.map (·.map id) basisRows)) (IsDecodingQuery Λ.n Λ.k J)
        (1 + Λ.n.log2) 1 fun y => ∃ y', Λ.Decodes t √R J y' ∧ y = y'.map (·.map id) basisRows := by
  have hx := poly_decodingInput
  have lattice := poly_q hx.fst
  obtain ⟨s, C, h⟩ := exists_asksAsDecode (t := fun p => p.text.bind fun y => .pure (y.map (·.map id) basisRows))
    (paced_decode.map (paced_decode.listOr (fun _ => id) (fun _ => basisRows)
      (.log2_decodeSteps lattice.given_rank.bd)
      (.mem_decode lattice hx.snd.fst hx.snd.snd.fst (fun p => valid _) (·.2.1) (·.2.2))
      (.inr_decode lattice hx.snd.fst hx.snd.snd.fst (fun p => valid _) (·.2.1) (·.2.2)) .var Poly.var.basisRows))
    (fun _ => .bind (fun _ => id) fun _ _ => .pure) fun _ _ => le_of_eq rfl
  exact ⟨s, C, fun Λ t R J hR hJ => (h ⟨⟨Λ, t, R, J⟩, hR, hJ⟩).imp (fun _ => id) fun _ ⟨y, out, same⟩ =>
    ⟨y, Λ.decodes t hR hJ unimodular_lllText y out, same⟩⟩

end

/-- Theorem 11.14 -/
theorem exists_listDecoding : ∃ᵈ (s : Tape.Source) (C : ℕ), ListDecoding s.oracle C :=
  have ⟨s, C, h⟩ := exists_listDecoder
  ⟨s, C, fun Λ t R J hR hJ => (h Λ t R J hR hJ).imp (fun _ => id) (Λ.decodes t hR hJ unimodular_lllText)⟩

/-- The same for `J = 1`, in polynomial time. -/
theorem exists_uniqueDecoder : ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ (Λ : ModuleLattice) (t : Fin Λ.r → ℚ) (R : ℚ), 0 < R →
    WithOracle s.oracle C 1 1 (Λ.data, t, R) (decode Λ.n Λ.query.q t R 1) (fun y => y.n = Λ.n ∧ y.k = Λ.k + 1) 1 1
      ((decode Λ.n Λ.query.q t R 1).Out filtAns) := by
  let ι := {p : Σ Λ : ModuleLattice, (Fin Λ.r → ℚ) × ℚ // 0 < p.2.2}
  have hx := poly_widened (j := 1) (x := fun p : ι => (p.1.1.data, p.1.2)) fun _ => le_rfl
  have lattice := poly_q hx.fst
  have H (p : ι) := (valid p.1.1).decodeData p.2 le_rfl
  obtain ⟨s, C, closed⟩ := exists_withOracle (B := fun _ => 16) (Q := 1) (d := 1) (fun _ => le_rfl)
    (.decode (un_n hx.fst) lattice hx.snd.fst hx.snd.snd (.const 1) (fun p => valid _) (·.2) fun _ => le_rfl)
    (fun _ => decodeSteps_le) (fun _ => by decide)
    (fun p y o => ⟨⟨(decode_asks (H p) y o).1, (decode_asks (H p) y o).2.1⟩, (bdd_asks (H p) y o).2⟩)
    (Feas.bdd (un_n hx.fst) lattice hx.snd.fst hx.snd.snd (fun p => valid _) (·.2)).asks
    (fun p => (bdd_wp_le (H p) 1 0).trans_eq (by simp))
    (fun p m => have ⟨_, degree⟩ := (valid p.1.1).pow_two; (decode_calls_le_one degree _ _ _ _ _ m).trans_eq (by simp))
    fun _ _ => id
  exact ⟨s, C + 4, fun Λ t R hR => (closed ⟨⟨Λ, t, R⟩, hR⟩).mono le_rfl (by simp)⟩

/-- Corollary 11.15 -/
theorem exists_uniqueDecoding : ∃ᵈ (s : Tape.Source) (C : ℕ), UniqueDecoding s.oracle C := by
  obtain ⟨s, C, h⟩ := exists_uniqueDecoder
  refine ⟨s, C, fun Λ t R hR => (h Λ t R hR).imp (fun _ => id) fun y out => ?_⟩
  have two : decodingRatio 1 = 2 := QL.vJ_one
  simpa [ModuleLattice.Decodes, two] using Λ.decodes t hR le_rfl unimodular_lllText y out

/-- Corollary 11.17, with the radius of the library. -/
theorem exists_asksBelow : ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ (Λ : ModuleLattice) (t : Fin Λ.r → ℚ) (γ : ℚ), 1 < γ →
    WithOracle s.oracle C (leastListIndex γ) (2 ^ (C * (leastListIndex γ + 1) ^ 2)) (Λ.data, t, γ)
    (decodeBelow Λ.n Λ.query.q t γ)
      (fun y => y = Λ.query ∨ IsDecodingQuery Λ.n Λ.k (leastListIndex γ) y ∧ (2 < γ → y.n = Λ.n ∧ y.k = Λ.k + 1))
      (if 2 < γ then 2 else 2 + Λ.n.log2) (if Λ.n = · then 2 else 1)
      ((decodeBelow Λ.n Λ.query.q t γ).Out filtAns) := by
  let ι := {p : Σ Λ : ModuleLattice, (Fin Λ.r → ℚ) × ℚ // 1 < p.2.2}
  have one_le (p : ι) : 1 ≤ leastListIndex p.1.2.2 := (vJLt_leastJ p.2).1
  have hx := poly_widened (x := fun p : ι => (p.1.1.data, p.1.2)) one_le
  have asks (p : ι) := have ⟨_, hq, hΛ⟩ := p.1.1.exists_realizes; decodeBelow_asks (τ := p.1.2.1) hq hΛ p.2
  have above (p : ι) (lt : 2 < p.1.2.2) := have ⟨_, hq, hΛ⟩ := p.1.1.exists_realizes
    And.intro (decodeBelow_asks_of_two_lt (τ := p.1.2.1) hq hΛ lt) (decodeBelow_calls_of_two_lt (τ := p.1.2.1) hq hΛ lt)
  obtain ⟨s, C, closed⟩ := exists_withOracle (Q := fun p : ι => if 2 < p.1.2.2 then 2 else 2 + p.1.1.n.log2)
    (d := fun p m => if p.1.1.n = m then 2 else 1) (ok := fun p y => y = p.1.1.query ∨
      IsDecodingQuery p.1.1.n p.1.1.k (leastListIndex p.1.2.2) y ∧ (2 < p.1.2.2 → y.n = p.1.1.n ∧ y.k = p.1.1.k + 1))
    one_le
    (.decodeBelow (un_n hx.fst) (poly_q hx.fst) hx.snd.fst hx.snd.snd (fun p => valid _) (·.2) pbd_widened)
    (fun _ => decodeSteps_le) (fun _ => Nat.one_le_two_pow)
    (fun p y asked => by
      by_cases same : y = p.1.1.query
      · subst same
        exact ⟨⟨p.1.1.valid, p.1.1.one_le_k⟩, .inl rfl⟩
      · have h := (asks p y asked).resolve_left same
        exact ⟨⟨h.1, h.2.1⟩, .inr ⟨h, fun lt => (((above p lt).1 y asked).resolve_left same).2⟩⟩)
    (decodeBelow_asks_small (un_n hx.fst) (poly_q hx.fst) hx.snd.fst hx.snd.snd (fun p => valid _) (·.2) pbd_widened)
    (fun p => by
      split_ifs with lt
      exacts [(above p lt).2, decodeBelow_calls ..])
    (fun p m => have ⟨_, degree⟩ := (valid p.1.1).pow_two
      (decodeBelow_calls_at degree _ _ _ _ m).trans_eq (by split <;> simp))
    fun _ _ => id
  refine ⟨s, C + 1, fun Λ t γ hγ => (closed ⟨⟨Λ, t, γ⟩, hγ⟩).mono (one_le ⟨_, hγ⟩) ?_⟩
  generalize leastListIndex (γ : ℝ) = J
  have small : J ≤ 2 ^ (J + 1) ^ 2 := J.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by nlinarith))
  calc 2 ^ (J + 1) ^ 2 * J ^ C ≤ 2 ^ (J + 1) ^ 2 * (2 ^ (J + 1) ^ 2) ^ C := by gcongr
    _ = 2 ^ ((C + 1) * (J + 1) ^ 2) := by ring
    _ ≤ _ := Nat.le_mul_of_pos_right _ two_pos

/-- Corollary 11.17 -/
theorem exists_decodingBelow : ∃ᵈ (s : Tape.Source) (C : ℕ), DecodingBelow s.oracle C :=
  have ⟨s, C, h⟩ := exists_asksBelow
  ⟨s, C, inferInstance, quickGap, fun Λ t γ hγ => (h Λ t γ hγ).imp (fun _ => id)
    ((Λ.sure_decodeBelow _ hγ).mono fun _ ⟨far, nodup, lists, few, _⟩ => ⟨far, ⟨nodup, lists⟩, few⟩)⟩

/-- Text after Theorem B: GapSVP. -/
theorem exists_gapWithOracle : ∃ᵈ (s : Tape.Source) (C : ℕ), GapWithOracle s.oracle C := by
  let ι := {p : ModuleLattice × ℚ // 0 < p.2}
  have hx := poly_widened (j := 1) (x := fun p : ι => (p.1.1.data, p.1.2)) fun _ => le_rfl
  have brisk := Text.brisk_gapSVP (un_n hx.fst) (poly_q hx.fst) hx.snd fun p => valid _
  have asks (p : ι) : (Text.gapSVP p.1.1.n p.1.1.query.q p.1.2).Asks filtAns (· = p.1.1.query) :=
    .bind (.ask rfl) fun _ _ => .step
  obtain ⟨s, C, closed⟩ := exists_withOracle (T := 1) (B := 1) (Q := 1) (d := 1) (ok := fun p : ι => (· = p.1.1.query))
    (fun _ => le_rfl) (.feas brisk fun _ _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun p => (asks p).mono (by rintro _ rfl; exact ⟨⟨p.1.1.valid, p.1.1.one_le_k⟩, rfl⟩)) brisk.feas.asks
    (fun _ => (Text.gapSVP_cost ..).trans_eq (by simp)) (fun _ _ => (Text.gapSVP_cost ..).trans (by split <;> simp))
    fun p => have ⟨_, hq, hΛ⟩ := p.1.1.exists_realizes
      Text.gapSVP_sure hΛ p.1.1.one_le hq (sqrt_pos.2 (mod_cast p.2)) (sq_sqrt (mod_cast p.2.le))
  exact ⟨s, C, fun Λ D hD => (closed ⟨⟨Λ, D⟩, hD⟩).mono (c := 0) le_rfl (by simp)⟩

/-- Text after Theorem B: GapSVP for `k = 1`. -/
theorem exists_gapRankOne : ∃ᵈ (s : Machine.Source) (C : ℕ), GapRankOne s.plain C := by
  have hx := Poly.given (x := fun p : ModuleLattice × ℚ => (p.1.data, p.2))
  obtain ⟨s, C, runs⟩ := (Text.poly_gapSVP_one (poly_q hx.fst) hx.snd).decide.exists_fp
  refine ⟨s, C, (runs C le_rfl).1, fun Λ D rank hD => ⟨_, (runs C le_rfl).2 (Λ, D), ?_⟩⟩
  obtain ⟨_, hq, hΛ⟩ := Λ.exists_realizes
  simpa only [decide_eq_true_eq] using
    Text.gapSVP_one hΛ hq rank (sqrt_pos.2 (mod_cast hD)) (sq_sqrt (mod_cast hD.le))

open MLWE Negacyclic

/-- The time of Corollary 12.2, with the output in rows of coefficients. -/
private theorem paced_answerRows {Γ : Ctx} {a q d m J : Γ.ι → ℕ}
    {A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) (NegacyclicMod (2 ^ a i) (q i))}
    {u : ∀ i, Fin (m i) → NegacyclicMod (2 ^ a i) (q i)} {ω : Γ.ι → ℝ} {ωsq R : Γ.ι → ℚ} (hn : PolyU Γ fun i => 2 ^ a i)
    (hq : Poly Γ q) (hd : PolyU Γ d) (hm : PolyU Γ m) (hA : Poly Γ A) (hu : Poly Γ u) (hω : Poly Γ ωsq) (hJ : Poly Γ J)
    (hR : Poly Γ R) (q0 : ∀ i, q i ≠ 0) (ω0 : ∀ i, ω i ≠ 0) (sq : ∀ i, ω i ^ 2 = ωsq i) (R0 : ∀ i, 0 < R i)
    (J1 : ∀ i, 1 ≤ J i) :
    Paced Γ (fun _ => []) (fun i => decodeSteps ((d i + m i) * 2 ^ a i) (J i))
    (fun i => decodeSteps ((d i + m i) * 2 ^ a i) (J i)) (fun _ => filtAns) fun i =>
      (solutions (A i) (u i) (ωsq i) (J i) (R i)).bind fun y => .pure (answerRows y) :=
  have solved := paced_solutions hn hq hd hm hA hu hω hJ hR q0 ω0 sq R0 J1
  have ⟨members, bases⟩ := small_solutions hn hq hd hm hA hu hω hR q0 ω0 sq R0 J1
  solved.map (solved.listOr (fun _ => rowsOf) (fun _ => List.map rowsOf) (by poly [PBd.log2_decodeSteps]) members bases
    Poly.var.rowsOf (Poly.var.list_map Poly.var.rowsOf))

/-- The inputs of Corollary 12.2. -/
private structure SolutionsInput : Type where
  (a d m q : ℕ) (A : Rows (m * d) (2 ^ a)) (u : Rows m (2 ^ a)) (ωsq : ℚ) (J : ℕ) (R : ℚ)
  one_le_d : 1 ≤ d
  one_le_m : 1 ≤ m
  two_le : 2 ≤ q
  one_le_ωsq : 1 ≤ ωsq
  one_le_J : 1 ≤ J
  pos : 0 < R

namespace SolutionsInput

private theorem q_ne (p : SolutionsInput) : p.q ≠ 0 := (two_pos.trans_le p.two_le).ne'

private theorem ω_ne (p : SolutionsInput) : √(p.ωsq : ℝ) ≠ 0 :=
  (sqrt_pos.2 (mod_cast one_pos.trans_le p.one_le_ωsq)).ne'

private theorem ω_sq (p : SolutionsInput) : √(p.ωsq : ℝ) ^ 2 = p.ωsq :=
  sq_sqrt (mod_cast zero_le_one.trans p.one_le_ωsq)

private theorem spec (p : SolutionsInput) :
    (solutionRows p.q p.A p.u p.ωsq p.J p.R).Asks filtAns (IsDecodingQuery (2 ^ p.a) (p.d + p.m) p.J) ∧
    (solutionRows p.q p.A p.u p.ωsq p.J p.R).Sure filtAns
      (IsAnswer p.q p.A p.u √p.ωsq √p.R (decodingRatio p.J * √p.R)) :=
  have := NeZero.mk p.q_ne
  have pos : 0 < √(p.R : ℝ) := sqrt_pos.2 (mod_cast p.pos)
  have sq : √(p.R : ℝ) ^ 2 = p.R := sq_sqrt (mod_cast p.pos.le)
  ⟨(solutions_asks p.ω_ne p.ω_sq pos sq p.one_le_J).bind fun _ _ => .pure,
    (solutions_sure p.ω_ne p.ω_sq pos sq p.one_le_J).bind fun _ hy => .pure (isAnswer_rows p.ω_ne p.ω_sq hy)⟩

/-- The degree and the ranks are read in unary off the tables of coefficients. -/
private theorem sizes {Γ : Ctx} {p : Γ.ι → SolutionsInput} (hd : Poly Γ fun i => (p i).d) (hA : Poly Γ fun i => (p i).A)
    (hu : Poly Γ fun i => (p i).u) :
    PolyU Γ (fun i => 2 ^ (p i).a) ∧ PolyU Γ (fun i => (p i).d) ∧ PolyU Γ fun i => (p i).m :=
  have rows : PolyU Γ fun i => (p i).m * (p i).d := by poly
  have row : Poly Γ fun i => (p i).u ⟨0, (p i).one_le_m⟩ := by poly
  ⟨by poly, .of_le hd rows fun i => Nat.le_mul_of_pos_left _ (p i).one_le_m, by poly⟩

end SolutionsInput

open SolutionsInput in
/-- Corollary 12.2 -/
theorem exists_solutions : ∃ᵈ (s : Tape.Source) (C : ℕ), Solutions s.oracle C := by
  let Γ : Ctx := widened 1 fun p : SolutionsInput => (p.d, p.q, p.A, p.u, p.ωsq, p.J, p.R)
  have hx : Poly Γ fun p => (p.d, p.q, p.A, p.u, p.ωsq, p.J, p.R) := poly_widened fun _ => le_rfl
  have hA : Poly Γ (·.A) := hx.snd.snd.fst
  have hu : Poly Γ (·.u) := hx.snd.snd.snd.fst
  have numbers : Poly Γ fun p => (p.ωsq, p.J, p.R) := hx.snd.snd.snd.snd
  have hω : Poly Γ (·.ωsq) := numbers.fst
  have hJ : Poly Γ (·.J) := numbers.snd.fst
  have hR : Poly Γ (·.R) := numbers.snd.snd
  obtain ⟨hn, hd, hm⟩ := sizes (Γ := Γ) (p := fun p => p) hx.fst hA hu
  have hq : Poly Γ (·.q) := hx.snd.fst
  have matrix : Poly Γ fun p => matOfRows p.q p.A := .matOfRows hq hd hm hA
  have vector : Poly Γ fun p => reduceVector p.q (ofRows p.u) := .modQ hq hu.cyc_ofRows
  have short := solutions_asks_small hn hq hd hm matrix vector hω hJ hR q_ne ω_ne ω_sq pos one_le_J
  obtain ⟨s, C, closed⟩ := exists_withOracle (t := fun p : SolutionsInput => solutionRows p.q p.A p.u p.ωsq p.J p.R)
    (good := fun p => IsAnswer p.q p.A p.u √p.ωsq √p.R (decodingRatio p.J * √p.R)) (Q := fun p => 1 + p.a) (d := 1)
    (fun _ => le_rfl) (paced_answerRows hn hq hd hm matrix vector hω hJ hR q_ne ω_ne ω_sq pos one_le_J)
    (fun _ => decodeSteps_le) (fun _ => Nat.one_le_two_pow) (fun p => p.spec.1.mono fun _ h => ⟨⟨h.1, h.2.1⟩, h⟩)
    (short.mono fun _ _ h => h.resolve_right (by rintro ⟨_, _, late⟩; exact late))
    (fun _ => (solutions_calls ..).trans_eq (by rw [Nat.log2_two_pow]))
    (fun _ _ => (solutions_calls_le_one ..).trans_eq (by simp)) fun p => p.spec.2
  exact ⟨s, C, fun a d m q A u ωsq J R hd hm hq hω hJ hR =>
    (closed ⟨a, d, m, q, A, u, ωsq, J, R, hd, hm, hq, hω, hJ, hR⟩).mono (c := 0) le_rfl (by simp)⟩

/-- The inputs of Corollary 12.2 over `R/qR`. -/
private structure RingInput : Type where
  (a d m q : ℕ) (A : Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q)) (u : Fin m → NegacyclicMod (2 ^ a) q)
  (ωsq : ℚ) (J : ℕ) (R : ℚ)
  one_le_d : 1 ≤ d
  one_le_m : 1 ≤ m
  two_le : 2 ≤ q
  one_le_ωsq : 1 ≤ ωsq
  one_le_J : 1 ≤ J
  pos : 0 < R

/-- The same for a program that is given the matrix and the vector over `R/qR`. -/
theorem exists_solutionsOverRings : ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ (a d m q : ℕ)
    (A : Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q)) (u : Fin m → NegacyclicMod (2 ^ a) q) (ωsq : ℚ) (J : ℕ)
    (R : ℚ), 1 ≤ d → 1 ≤ m → 2 ≤ q → 1 ≤ ωsq → 1 ≤ J → 0 < R →
      WithOracle s.oracle C 1 (2 ^ (J + 1) ^ 2) (q, A, u, ωsq, J, R)
        ((solutions A u ωsq J R).bind fun y => .pure (answerRows y)) (IsDecodingQuery (2 ^ a) (d + m) J) (1 + a) 1
        fun y => ∃ z, MLWE.IsAnswer A u √ωsq √R (decodingRatio J * √R) z ∧ y = answerRows z := by
  let Γ : Ctx := widened 1 fun p : RingInput => (p.q, p.A, p.u, p.ωsq, p.J, p.R)
  have hx : Poly Γ fun p => (p.q, p.A, p.u, p.ωsq, p.J, p.R) := poly_widened fun _ => le_rfl
  have hA : Poly Γ (·.A) := hx.snd.fst
  have hu : Poly Γ (·.u) := hx.snd.snd.fst
  have numbers : Poly Γ fun p => (p.ωsq, p.J, p.R) := hx.snd.snd.snd
  have row : Poly Γ fun p => p.A ⟨0, p.one_le_m⟩ := by poly
  have entry : Poly Γ fun p => p.u ⟨0, p.one_le_m⟩ := by poly
  have hd : PolyU Γ (·.d) := by poly
  have hm : PolyU Γ (·.m) := by poly
  have q_ne (p : RingInput) : p.q ≠ 0 := (two_pos.trans_le p.two_le).ne'
  have ω_ne (p : RingInput) : √(p.ωsq : ℝ) ≠ 0 := (sqrt_pos.2 (mod_cast one_pos.trans_le p.one_le_ωsq)).ne'
  have ω_sq (p : RingInput) : √(p.ωsq : ℝ) ^ 2 = p.ωsq := sq_sqrt (mod_cast zero_le_one.trans p.one_le_ωsq)
  have pos (p : RingInput) : 0 < √(p.R : ℝ) := sqrt_pos.2 (mod_cast p.pos)
  have sq (p : RingInput) : √(p.R : ℝ) ^ 2 = p.R := sq_sqrt (mod_cast p.pos.le)
  have short := solutions_asks_small entry.cyc_degree hx.fst hd hm hA hu numbers.fst numbers.snd.fst numbers.snd.snd
    q_ne ω_ne ω_sq (·.pos) (·.one_le_J)
  obtain ⟨s, C, closed⟩ := exists_withOracle
    (t := fun p : RingInput => (solutions p.A p.u p.ωsq p.J p.R).bind fun y => .pure (answerRows y))
    (good := fun p y => ∃ z, MLWE.IsAnswer p.A p.u √p.ωsq √p.R (decodingRatio p.J * √p.R) z ∧ y = answerRows z)
    (Q := fun p => 1 + p.a) (d := 1) (fun _ => le_rfl)
    (paced_answerRows entry.cyc_degree hx.fst hd hm hA hu numbers.fst numbers.snd.fst numbers.snd.snd q_ne ω_ne ω_sq
      (·.pos) (·.one_le_J))
    (fun _ => decodeSteps_le) (fun _ => Nat.one_le_two_pow)
    (fun p => have := NeZero.mk (q_ne p)
      ((solutions_asks (ω_ne p) (ω_sq p) (pos p) (sq p) p.one_le_J).bind fun _ _ => .pure).mono fun _ h =>
        ⟨⟨h.1, h.2.1⟩, h⟩)
    (short.mono fun _ _ h => h.resolve_right (by rintro ⟨_, _, late⟩; exact late))
    (fun _ => (solutions_calls ..).trans_eq (by rw [Nat.log2_two_pow]))
    (fun _ _ => (solutions_calls_le_one ..).trans_eq (by simp)) fun p => have := NeZero.mk (q_ne p)
      (solutions_sure (ω_ne p) (ω_sq p) (pos p) (sq p) p.one_le_J).bind fun z good => .pure ⟨z, good, rfl⟩
  exact ⟨s, C, fun a d m q A u ωsq J R hd hm hq hω hJ hR =>
    (closed ⟨a, d, m, q, A, u, ωsq, J, R, hd, hm, hq, hω, hJ, hR⟩).mono (c := 0) le_rfl (by simp)⟩

end QL.ModuleLattices
