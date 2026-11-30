/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Side.Scaled
public import QL.P01.Codes.Hull
import QL.P01.Conjectures.Gap
import QL.P01.Conjectures.Decompose
import QL.P01.Apply.EndIsoms
import QL.Close.Format.Printed
import QL.Data.Number.Root
import QL.P01.Twostep.Correct
import QL.Machine.Runs.Halting
public import QL.Quantum.Long.Closings.Pile
import QL.P01.TwostepSteps
import QL.P01.Apply.Trusted
public import QL.P01.Apply.EndSolver
import QL.Lattice.Euclid.Integer.Relations
import QL.Poly.Tactic.Reuse.Unpack
import QL.LinAlg.Integer.Codes

/-! # Section 31.4: search LIP for Barnes-Wall lattices and for Construction A lattices, on the trusted machine

The algorithms of Theorem 31.7 (b) and of Corollary 42.6 (a) solve wc-sLIP within their bounds. -/

public section

namespace QL.Iso

open Matrix Alg Real QL.Pair QL.Codes QL.Long QL.Sharp
open scoped Function

private theorem isIsometry_inverse {n : ℕ} {Q Q' φ : Matrix (Fin n) (Fin n) ℚ} (hQ : Q.PosDef)
    (hφ : Pair.IsIsometry Q (integerVectors _) Q' (integerVectors _) φ) : IsIsometry Q' Q (inverse φ) := by
  obtain ⟨ψ, left, right⟩ := hφ.exists_inv hQ
  have back := hφ.inv left right
  rw [inverse, inv_eq_left_inv left, isIsometry_iff, ratM_num fun _ => back.mulVec_mem]
  exact back

variable {r : ℕ} (Q Q' : Matrix (Fin r) (Fin r) ℚ) {𝒞 : Circuits}

/-! ## Barnes-Wall lattices: the algorithm of Theorem 31.7 (b) -/

variable {Q} in
theorem IsScaledBarnesWall.posDef (h : IsScaledBarnesWall Q) : Q.PosDef := by
  obtain ⟨j, G, c, -, -, hc, eq, bw⟩ := h
  exact eq ▸ (isBW bw).1.map_intCast.smul hc

variable {Q} in
/-- PAPER. Section 31.1: the number `a > 0` with `a^n det G = 2^(n/2)` is rational, and `a G` is an integral form that
is scaled as in part (c) of Theorem 31.7 and satisfies the hypothesis of (b). -/
theorem IsScaledBarnesWall.exists_scaled (h : IsScaledBarnesWall Q) : 0 < barnesWallScale Q ∧
    barnesWallScale Q ^ r * Q.det = 2 ^ (r / 2) ∧ 2 ≤ r ∧
    ∃ G, barnesWallScale Q • Q = ratM G ∧ Matrix.PosDef G ∧ AbsIrr (osh G) ∧
      Nonempty (((Fin r → ℤ) ⧸ rows G) ≃+ (Fin (r / 2) → ZMod 2)) := by
  have det_pos := h.posDef.det_pos
  obtain ⟨j, G, c₀, hj, rfl, hc₀, eq, bw⟩ := h
  obtain ⟨c₁, G', hc₁, scaled, bw', ⟨d⟩⟩ := bw.exists_scale hj
  obtain ⟨c, hc, scaled⟩ : ∃ c : ℚ, 0 < c ∧ c • Q = ratM G' :=
    ⟨c₁ / c₀, by positivity, by rw [eq, smul_smul, div_mul_cancel₀ _ hc₀.ne', scaled]⟩
  have form := (isBW bw').1
  have det_eq : (ratM G').det = 2 ^ (4 ^ j / 2) := by
    have det_pos := form.det_pos
    have index := (Nat.card_congr d.toEquiv).symm.trans (card_quotient_rowSpan det_pos.ne')
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin] at index
    rw [det_map_ringHom, eq_intCast, ← Int.natAbs_of_nonneg det_pos.le, ← index]
    norm_cast
  have power : 2 ^ (4 ^ j / 2) / Q.det = c ^ 4 ^ j := by
    rw [← det_eq, ← scaled, det_smul, Fintype.card_fin, mul_div_cancel_right₀ _ det_pos.ne']
  have scale : barnesWallScale Q = c := by
    rw [barnesWallScale, power, Rat.num_pow, Rat.den_pow, Int.toNat_pow_of_nonneg (Rat.num_nonneg.2 hc.le),
      Nat.nthRoot_pow (by positivity), Nat.nthRoot_pow (by positivity), ← Int.cast_natCast,
      Int.toNat_of_nonneg (Rat.num_nonneg.2 hc.le), Rat.num_div_den]
  exact ⟨scale ▸ hc, by rw [scale, ← power, div_mul_cancel₀ _ det_pos.ne'],
    le_trans (by norm_num) (Nat.pow_le_pow_right four_pos hj), G', scale ▸ scaled, form,
    barnesWallSpans j hj G' bw' ⟨d⟩, ⟨d⟩⟩

/-- Two rational forms, and `ε`. -/
structure ScaledQuery extends GramQuery where
  m' : ℕ
  G' : Matrix (Fin m') (Fin m') ℚ

@[fields] instance : Enc ScaledQuery := ⟨fun x => enc (x.toGramQuery, UnaryNumber.mk x.m', x.G')⟩

namespace ScaledQuery

variable (x : ScaledQuery)

/-- The input of that algorithm: the two forms, scaled as in Theorem 31.7 (c). -/
@[reducible] private def call : TwoQuery :=
  ⟨⟨x.m, (barnesWallScale x.G • x.G).map Rat.num, x.ε⟩, x.m', barnesWallScale x.G • x.G'⟩

/-- The first form is that of a Barnes-Wall lattice in some scaling. -/
structure Valid : Prop where
  mem : IsScaledBarnesWall x.G
  posDef' : x.G'.PosDef
  eps : SmallEps x.ε

/-- `φ` is an isometry `X → X'`. -/
@[expose] def Wanted (φ : Matrix (Fin x.m) (Fin x.m) ℚ) : Prop :=
  ∃ h : x.m = x.m', Pair.IsIsometry x.G (integerVectors _) (x.G'.submatrix (Fin.cast h) (Fin.cast h))
    (integerVectors _) φ

variable {x} (v : x.Valid)
include v

private theorem Valid.call : x.call.Valid := by
  obtain ⟨pos, -, two, G, eq, form, spans, -⟩ := v.mem.exists_scaled
  simp only [ScaledQuery.call, eq, Matrix.map_num_intCast]
  exact ⟨⟨one_le_two.trans two, form, v.eps⟩, two, spans, v.posDef'.smul pos⟩

private theorem Valid.wanted_iff {φ} : x.call.Wanted φ ↔ x.Wanted φ := by
  obtain ⟨pos, -, -, G, eq, -⟩ := v.mem.exists_scaled
  have integral : ratM ((barnesWallScale x.G • x.G).map Rat.num) = barnesWallScale x.G • x.G := by
    rw [eq, Matrix.map_num_intCast]
  refine exists_congr fun h => ?_
  have same : φᵀ * (barnesWallScale x.G • x.G').submatrix (Fin.cast h) (Fin.cast h) * φ = barnesWallScale x.G • x.G ↔
      φᵀ * x.G'.submatrix (Fin.cast h) (Fin.cast h) * φ = x.G := by
    rw [submatrix_smul, Pi.smul_apply, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul, smul_right_inj pos.ne']
  exact ⟨fun iso => ⟨same.1 (iso.form.trans integral), iso.onto⟩,
    fun iso => ⟨(same.2 iso.form).trans integral.symm, iso.onto⟩⟩

end ScaledQuery

/-- The answer is a list of isometries. -/
@[expose, reducible] def scaledSig : Interface := ⟨ScaledQuery, fun x => List (Matrix (Fin x.m) (Fin x.m) ℚ)⟩

/-- Find all isometries. -/
@[expose] def scaledTask : Task scaledSig where
  Valid := ScaledQuery.Valid
  Ok x l := ∀ φ ∈ l, x.Wanted φ
  Good x l := ∀ φ, x.Wanted φ → φ ∈ l
  eps x := x.ε

/-- The two forms are scaled. -/
private def scaling (x : ScaledQuery) : Alg runSig (Matrix (Fin x.m) (Fin x.m) ℚ × Matrix (Fin x.m') (Fin x.m') ℚ) :=
  (Alg.step [31, 0, 5] (barnesWallScale x.G)).bind fun a => .step [31, 0, 6] (a • x.G, a • x.G')

/-- Then the rounds of Theorem 31.7 (b) follow. -/
private noncomputable def scaledRounds (t : ∀ q, Alg runSig (twSig.Answer q)) :=
  (oshRounds t).comap (X' := scaledSig) (fun x => (barnesWallScale x.G • x.G, barnesWallScale x.G • x.G')) scaling
    (fun _ => True) ScaledQuery.call (fun _ => (⟨⟩, none)) fun _ l => l

private theorem shown_scaledRounds {x : ScaledQuery} {E : Type} {D : Display runSig E} {l a}
    (h : ((scaledRounds 𝒞.tw).alg x).Shown D l (some a)) :
    ((matchScaled x.G x.G' x.ε).subst 𝒞.oshIsoms).Shown D l (some a) := by
  obtain ⟨_, _, _, _, front, rfl, rfl, call⟩ := Rounds.shown_comap _ h
  obtain ⟨_, _, _, scale, forms, rfl⟩ := shown_bind.1 front
  obtain ⟨_, -, rfl⟩ := shown_map.1 scale
  obtain ⟨_, -, rfl⟩ := shown_map.1 forms
  rw [List.append_assoc]
  exact scale.bind (forms.bind (shown_oshRounds call))

/-- The number `a^n = 2^(n/2) / det G` is formed once. -/
private theorem poly_scale {Γ : Ctx} {n : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} (hn : PolyU Γ n)
    (hG : Poly Γ G) : Poly Γ fun i => barnesWallScale (G i) := by
  have power : Poly Γ fun i => (2 : ℚ) ^ (n i / 2) / (G i).det := by poly
  poly [barnesWallScale]

private theorem solves_scaled [Lagrange.Program] (h : 𝒞.Good) :
    scaledTask.SolvesInRounds (scaledRounds 𝒞.tw) (fun x => T 0 x.m x.m 1)
    (fun x => T 0 1 x.m 1) (fun x => (2 * x.m ^ 2) ^ (2 * x.m.log2)) 1 1 := by
  have hx : Poly (.asked scaledSig scaledTask.Valid) fun x => (x.1 : ScaledQuery) := ⟨.inp, .sz⟩
  let known := (Ctx.asked scaledSig scaledTask.Valid).ext _
    fun x => (· = (barnesWallScale x.1.G • x.1.G, barnesWallScale x.1.G • x.1.G'))
  have forms : Poly known fun p => (barnesWallScale p.1.1.G • p.1.1.G, barnesWallScale p.1.1.G • p.1.1.G') :=
    Poly.var.congr (·.2.2)
  have first := ScaledQuery.poly_toGramQuery hx
  have call : Poly known fun p => p.1.1.call :=
    TwoQuery.poly_of (FormQuery.poly_of (GramQuery.polyU_m first).weaken (forms.fst.matrix_map Poly.var.rat_num)
      (GramQuery.poly_ε first).weaken) (ScaledQuery.polyU_m' hx).weaken forms.snd
  exact (solves_oshIsoms h.solves_tw).comap (T' := scaledTask)
    (.bind (fun _ _ ⟨_, allowed, mem⟩ => allowed _ mem)
      (.step _ (poly_scale (GramQuery.polyU_m first) (GramQuery.poly_G first))) (.step _ (by poly)))
    (fun _ => .step_bind (.step rfl)) (.const True) call.weakenSub
    ((PolyT.const .nil).congr fun p => (p.2 trivial).elim) (fun _ v _ => v.call)
    (fun _ l v _ ok => ⟨fun φ mem => v.wanted_iff.1 (ok φ mem), fun all φ wanted => all φ (v.wanted_iff.2 wanted)⟩)
    (fun _ _ no => (no trivial).elim) fun _ v => ⟨v.eps.1.le, le_rfl⟩

/-- After Theorem 31.7: all isometries, for the Barnes-Wall lattices of rank `4^j` in any scaling. -/
theorem exists_scaledIsometries [Lagrange.Program] (h : 𝒞.Good) :
    ∃ᵈ (P : Source₂) (C : ℕ), ScaledIsometries P.prog C := by
  let ι := {x : ScaledQuery // x.Valid}
  have hx := Poly.given (x := fun x : ι => (x.1.G, x.1.G', x.1.ε))
  unpack hx with hG hG' hε
  have hm := hG.enum_of_matrix.un
  have first := GramQuery.poly_of (Γ := .given _) (x := fun x : ι => x.1.toGramQuery) hm hG hε
  have hq := ScaledQuery.poly_of (Γ := .given _) (x := fun x : ι => x.1) first hG'.enum_of_matrix.un hG'
  obtain ⟨P, C, books, H⟩ := exists_isoms h (solves_scaled h) (fun _ => rfl) (fun _ _ _ => IsomQuery.asks_retain)
    hq (·.2) hm
    (fun x => ⟨x.2.call.pos, (rows_le_leafCount x.1.G).trans (Nat.le_add_right ..)⟩)
    (fun x => (valid_osh ⟨x.2.call.toValid, x.2.call.two⟩).families x.2.call.irr)
    (u := fun x => (matchScaled x.1.G x.1.G' x.1.ε).subst Five.calls.oshIsoms)
    (fun _ _ _ _ run => (Circuits.via_oshIsoms.subst _).symm ▸ shown_scaledRounds run) (fun _ _ => id) fun _ _ => id
  exact ⟨P, C, books, fun n n' G G' ε mem posDef eps => H C le_rfl ⟨⟨⟨n, G, ε⟩, n', G'⟩, mem, posDef, eps⟩⟩

/-- An input of search LIP: a Gram matrix `Q` in the class `Mem`, and a Gram matrix `Q'` of an isometric lattice. -/
private structure IsometricPair (Mem : ∀ {n}, Matrix (Fin n) (Fin n) ℚ → Prop) where
  n : ℕ
  Q : Matrix (Fin n) (Fin n) ℚ
  Q' : Matrix (Fin n) (Fin n) ℚ
  mem : Mem Q
  isometric : Isometric Q' Q

open Program in
private theorem unique_found {β : Type} [Enc β] [Enc.Injective β] {ps input} :
    Program.Setting.Unique (β := Option β) ⟨ps, input, (·.elim [false] Program.objectCode)⟩ := by
  rintro (_ | y) (_ | y') l ⟨u, rfl⟩ le
  exacts [rfl, by simp [Program.objectCode] at le, by simp [Program.objectCode] at le,
    congrArg _ (unique_objectCode (s := Program.written 0 [] β) rfl y y' _ (List.prefix_append ..) le)]

open Program in
/-- Section 31.4: search LIP for the Barnes-Wall lattices of rank `4^j`, in any scaling, within the bounds of
Theorem 31.7 (b). -/
theorem exists_barnesWallSearch [Lagrange.Program] (h : 𝒞.Good) :
    ∃ᵈ (P : Source₂) (C : ℕ), SearchesBarnesWall P.prog C := by
  let ι := IsometricPair IsScaledBarnesWall
  let q (x : ι) : ScaledQuery := ⟨⟨_, x.Q, 1 / 3⟩, _, x.Q'⟩
  have valid x : (q x).Valid := ⟨x.mem, x.isometric.posDef x.mem.posDef, by norm_num [SmallEps, q]⟩
  have hx := Poly.given (x := fun x : ι => (x.Q, x.Q'))
  unpack hx with hQ hQ'
  have hn := hQ.un_dim
  obtain ⟨steps, space, le⟩ := gauges_front hn hn (fun x => ⟨(valid x).call.pos, (valid x).call.pos⟩)
    (same := Eq on fun x => enc x.n) fun _ _ e => congrArg₂ _ (Enc.Injective.inj e) (Enc.Injective.inj e)
  obtain ⟨o, given, gauge⟩ := opens_written fun x : ι => (x.Q, x.Q')
  have hq := ScaledQuery.poly_of (Γ := .given _) (x := q) (GramQuery.poly_of hn hQ (.const _)) hn hQ'
  replace hn := hn.le given
  have all := solves_scaled h
  obtain ⟨P, C, Λ, _, ⟨levels, -⟩, H⟩ :=
    o.inRounds o.plain (fun _ _ => congrArg Prod.fst) all (hq.le given) (fun _ => valid _)
    (gauge steps) (gauge space) (.one _) (.one _) (fun _ => ⟨T_zero .. ▸ one_le_T_zero, le _, le_rfl⟩) (by poly)
    (w := fun _ l => l.head?.elim [] fun φ => Machine.mark (inverse φ)) (by poly [inverse, Machine.mark])
    (lead := []) (by simp)
    (code := fun _ o => o.elim [false] Program.objectCode) (fun _ => unique_found)
    (value := fun _ r => r.flatten.head?.map inverse) fun _ r => by
      induction r with
      | nil => exact ⟨.replicate 63 false, rfl⟩
      | cons l r ih =>
        cases l
        · simpa using ih
        · simp [Program.objectCode, Machine.mark, bitsOf_eq]
  obtain ⟨books, m, read, seen⟩ := exists_books_by_kind h.answersOn fun _ => levels
  refine ⟨P, C + 3, books, fun n Q Q' mem isometric _ input ⟨rfl, given⟩ => ?_⟩
  let x : ι := ⟨n, Q, Q', mem, isometric⟩
  obtain ⟨runs, returns⟩ := H ⟨(x, input), rfl, given⟩
  constructor
  · obtain ⟨B, sees, seen⟩ := seen ⟨(x, input), rfl, given⟩ _
    refine ((runs B _ sees sees_streams.mono).mono fun l y ⟨r, run, output⟩ => ?_).runsCircuits (n := m) (read := read)
    have listed := seen (fun _ _ => subset_rfl) ((Circuits.via_oshIsoms.subst _).symm ▸
      shown_scaledRounds (x := q x) (Rounds.shown_of_quiet (fun _ _ => IsomQuery.asks_retain) run))
    exact output ▸ shown_map.2 ⟨_, listed, rfl⟩
  · have query := (valid x).call
    have long : leafCount (Q, Q') ≤ 64 * input.length := (Gives.begins ⟨rfl, given⟩).size_le.trans (by omega)
    have two := o.two ⟨(x, input), rfl, given⟩
    have steps := steps_families_le (C :=
      C) query.pos ((rows_le_leafCount Q).trans ((Nat.le_add_right ..).trans long)) two
      ((valid_osh ⟨query.toValid, query.two⟩).families query.irr)
    have space := T_mono (C := C) (C' := C + 3) (by omega) (le_refl 1) (le_refl n) le_rfl (one_le_two.trans two)
    let results := (scaledRounds 𝒞.tw).results (q x)
    have sure r (out : results.Out runLaws.ans r) := all.implements.sure _ (valid x) _ ⟨r, out, rfl⟩
    obtain ⟨ψ, hψ⟩ := isometric.exists_back mem.posDef
    have found r (out : results.Out runLaws.ans r) (good : scaledTask.Good (q x) r.flatten) :
        ∃ U ∈ r.flatten.head?.map inverse, IsIsometry Q' Q U := by
      obtain ⟨φ, head⟩ := Option.ne_none_iff_exists'.1
        (mt List.head?_eq_none_iff.1 (List.ne_nil_of_mem (good ψ ⟨rfl, hψ⟩)))
      exact ⟨_, congrArg _ head,
        isIsometry_inverse mem.posDef (sure r out φ (List.mem_of_mem_head? head)).2⟩
    let heads := results.bind fun r => .pure (r.flatten.head?.map inverse)
    have fails : (heads.prob runLaws fun y => ¬∃ U ∈ y, IsIsometry Q' Q U) ≤ .ofReal (1 / 3 : ℚ) :=
      (prob_mono (t := results) fun r out => mt (found r out)).trans (all.implements.prob _ (valid x))
    exact (returns C le_rfl).mono steps space fun _ below =>
      (succeeds_of_below (t := heads) (ok := ⊤) (below.of_wp_le fun _ => le_rfl) (by norm_num) (fun _ _ => trivial)
        fails).2

open Crypto Program in
/-- The program solves wc-sLIP. -/
theorem SearchesBarnesWall.searches [Means] [Sines] [∀ r ν, (smithTask r ν).Method] [∀ n, (elementsTask n).Method]
    [∀ n, (elementsUpToTask n).Method] [∀ n, (classBasisTask n).Method] [∀ n, (spanningTask n).Method]
    {P : Prog Empty Empty} {C : ℕ} (h : SearchesBarnesWall P C) {Q : Matrix (Fin r) (Fin r) ℚ}
    (mem : IsScaledBarnesWall Q) (κ : ℕ) : Searches P κ Q (T C r r (64 * κ)) := by
  intro Q' input isometric given
  have pos : 1 ≤ r := one_le_two.trans mem.exists_scaled.2.2.1
  have words : 1 ≤ 64 * κ := by have := given.begins.pos; have := given.1; omega
  obtain ⟨m, qubits, N, hN, halts, likely⟩ := ((h.choose_spec r Q Q' mem isometric κ input given).2.mono le_rfl
    (T_mono (C := C) le_rfl pos le_rfl le_rfl words) fun _ => id).within
  refine ⟨m, qubits, N, hN, halts, le_of_eq_of_le (by norm_num) (likely.trans (outputWeight_mono ?_))⟩
  rintro y ⟨_, ⟨U, rfl, good⟩, reads⟩
  exact ⟨U, good, reads⟩

/-! ## Construction A lattices: the algorithm of Corollary 42.6 (a) -/

/-- `Q` is a Gram matrix of `C + pℤ^r` for a prime `p` and a code of dimension `r/2` with trivial hull. -/
@[expose] def IsHalfCode : Prop :=
  Even r ∧ ∃ (p : ℕ) (_ : Fact p.Prime) (C : Grass p r (r / 2)), Codes.hull C.code = ⊥ ∧ IsConstructionA Q C.code

variable {Q Q'}

/-- PAPER. Section 31.4: the Gram determinant of `C + pℤ^r` is `p^r` if `C` has dimension `r/2`. -/
theorem det_eq_pow {p : ℕ} [Fact p.Prime] (even : Even r) {C : Submodule (ZMod p) (Fin r → ZMod p)}
    (dim : Module.finrank (ZMod p) C = r / 2) (h : IsConstructionA Q C.toAddSubgroup) (hQ : Q.PosDef) :
    Q.det = (p ^ r : ℕ) := by
  obtain ⟨B, rows_eq, rfl⟩ := h
  have det_eq : (ratM (B * Bᵀ)).det = (B.det.natAbs ^ 2 : ℕ) := by
    rw [det_map_ringHom, eq_intCast, det_mul, det_transpose, ← sq, ← Int.natAbs_sq]
    norm_cast
  have det_ne : B.det ≠ 0 := fun zero => hQ.det_pos.ne' (by rw [det_eq, zero]; simp)
  have index : B.det.natAbs = C.toAddSubgroup.index := by
    rw [← card_quotient_rowSpan det_ne, show rowSpan B = _ from rows_eq]
    exact Codes.index_preimage C.toAddSubgroup
  have card : Nat.card C.toAddSubgroup = p ^ (r / 2) :=
    (Module.natCard_eq_pow_finrank (K := ZMod p) (V := C)).trans (by rw [Nat.card_zmod, dim])
  have halves : p ^ r = p ^ (r / 2) * p ^ (r / 2) := by rw [← pow_add, ← two_mul, Nat.two_mul_div_two_of_even even]
  have product := C.toAddSubgroup.card_mul_index
  rw [card, Nat.card_fun, Nat.card_zmod, Nat.card_fin, halves,
    Nat.mul_right_inj (pow_ne_zero _ (NeZero.ne p))] at product
  rw [det_eq, index, product, halves, sq]

/-- The input of the algorithm of Corollary 42.6 (a). -/
private abbrev codeQuery (Q Q' : Matrix (Fin r) (Fin r) ℚ) : Codes.LipQuery := ⟨⟨r, Q, 1 / 3⟩, codePrime Q, Q'⟩

private theorem IsHalfCode.valid (h : IsHalfCode Q) (hr : 1 ≤ r) :
    Q.PosDef ∧ (Q'.PosDef → (codeQuery Q Q').Valid) := by
  obtain ⟨even, p, prime, C, trivial, lattice⟩ := h
  have code : IsCodeLattice p Q := ⟨C.code, trivial, lattice⟩
  have valid {S} (hS : S.PosDef) := code.valid (S' := S) (ε := 1 / 3) prime.out.two_le hr hS (by norm_num [SmallEps])
  have posDef : Q.PosDef := (valid .one).posDef
  refine ⟨posDef, fun hQ' => ?_⟩
  rw [codeQuery, codePrime, det_eq_pow even C.2 lattice posDef, Rat.num_natCast, Int.toNat_natCast,
    Nat.nthRoot_pow (by omega)]
  exact valid hQ'

/-- Section 31.4: search LIP for the lattices `C + pℤ^n` of codes of dimension `n/2` with trivial hull. -/
theorem exists_codeSearch [Lagrange.Program] (h : 𝒞.Good) : ∃ᵈ (P : Source₂) (C : ℕ), ∃ books,
    ∀ n (Q : Matrix (Fin n) (Fin n) ℚ), 1 ≤ n → IsHalfCode Q →
      SearchesBy P.prog books Q (searchByLip Q) fun β => T C n n β + 2 ^ logb 2 (2 * n) ^ C * β ^ C := by
  let ι := IsometricPair fun {n} Q => 1 ≤ n ∧ IsHalfCode Q
  have hx := Poly.given (x := fun x : ι => (x.Q, x.Q'))
  unpack hx with hQ hQ'
  have hn := hQ.un_dim
  have posDef (x : ι) : x.Q.PosDef := (x.mem.2.valid (Q' := 1) x.mem.1).1
  have valid (x : ι) : (codeQuery x.Q x.Q').Valid := (x.mem.2.valid x.mem.1).2 (x.isometric.posDef (posDef x))
  have timed : Timed (.given fun x : ι => (x.Q, x.Q')) runAll
      (fun x => (Alg.step [31, 0, 7] (codePrime x.Q)).bind (β := Option (Codes.Reduced x.n))
        fun p => 𝒞.reduce ⟨⟨_, x.Q, 1 / 3⟩, p, x.Q'⟩)
      (fun x => T 0 x.n x.n 1) fun x => T 0 1 x.n 1 := by
    refine .bind (fun _ _ ⟨_, allowed, mem⟩ => allowed _ mem) (.step _ (by poly [codePrime]))
      (h.solves_lip.quantum ?_ ?_)
    · exact Codes.LipQuery.poly_of (GramQuery.poly_of hn.weaken hQ.weaken (.const _)) .var hQ'.weaken
    · exact fun p => out_step.1 p.2.2 ▸ valid p.1
  obtain ⟨P, C, books, H⟩ := h.solvesLip (q := fun x : ι => codeQuery x.Q x.Q') hn valid timed
    (fun _ _ ⟨_, prime, out⟩ => by rwa [out_step.1 prime] at out) (fun _ _ => rfl)
    (g := (·.elim 0 inverse)) (fun _ _ => by poly [inverse])
    (((small_isometry hn hQ hQ' posDef).or (Poly.small (a := fun _ => 0) (by poly))).mono (by
      rintro x _ ⟨_ | φ, ok, rfl⟩
      exacts [.inr rfl, .inl (isIsometry_inverse (posDef x) (ok φ rfl))]))
    (u := fun x => searchByLip x.Q x.Q')
    (fun x _ _ o run => by
      obtain ⟨_, a, _, first, rest, rfl⟩ := shown_bind.1 run
      obtain ⟨_, p, _, prime, reduced, rfl⟩ := shown_bind.1 first
      rw [List.append_assoc]
      exact prime.bind (shown_map.2
        ⟨o, (Circuits.via_decompose.subst _).trans (𝒞.lip_eq _) ▸ reduced.bind rest, rfl⟩)) (ok := ⊤)
    (good := fun x => IsIsometry x.Q' x.Q) (by
      rintro x (_ | φ) ok <;> refine ⟨trivial, fun good => ?_⟩
      exacts [(x.isometric.exists_back (posDef x)).elim fun φ => (good rfl φ · |>.elim),
        isIsometry_inverse (posDef x) (ok φ rfl)])
  exact ⟨P, C, books, fun n Q hn mem Q' same => (H C le_rfl ⟨n, Q, Q', ⟨hn, mem⟩, same⟩).mono (fun _ _ => le_rfl)
    fun _ _ => (T_mono (C := C) le_rfl hn le_rfl le_rfl (by omega)).trans (le_add_of_nonneg_right (by positivity))⟩

end QL.Iso
