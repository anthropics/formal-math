/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Exchange.Flags.Words
public import QL.P01.Exchange.Flags.Solved
public import QL.P01.SharpEnds.Close
import QL.P01.LongCircuits.Bridge
import QL.Machine.Runs.Halting
import QL.Num.Logs.Basic

/-! # Theorems 40.3 and 31.5 on the trusted machine -/

public section

/-! ## The bounds of Theorems 40.3 and 31.5 are computed up to polynomial factors -/

namespace QL.Exchange

open Real QL.Long

variable {Γ : Ctx} {X Y : Γ.ι → ℝ} {same : Γ.ι → Γ.ι → Prop}

private theorem gauge_nat {n : Γ.ι → ℕ} (hn : Poly Γ n) (one : ∀ i, 1 ≤ n i) (blind : Indifferent same n) :
    Gauge Γ (n ·) (n ·) same :=
  ⟨n, _, ⟨hn, blind⟩, .const 2, fun i => by logs [one i]⟩

private theorem gauge_mul (h : Gauge Γ X X same) (h' : Gauge Γ Y Y same) :
    Gauge Γ (fun i => X i * Y i) (fun i => X i * Y i) same := by
  obtain ⟨n, p, hn, hp, le⟩ := id h
  obtain ⟨n', p', hn', hp', le'⟩ := id h'
  refine ⟨_, _, ⟨hn.1.nat_mul hn'.1, (hn.2.mk hn'.2).comp fun x => x.1 * x.2⟩, hp.mul hp', fun i => ?_⟩
  have succ : (n i * n' i + 1 : ℝ) ≤ (n i + 1) * (n' i + 1) := by logs
  exact ⟨by logs [h.pos i, h'.pos i, (le i).1, (le' i).1],
    succ.trans' (by simp) |>.trans (by logs [(le i).2, (le' i).2])⟩

/-- `a^((c/2) lg m)` lies between `a^⌊c ⌊lg m⌋ / 2⌋` and `a^c` times this number. -/
private theorem gauge_rpow {a m : Γ.ι → ℕ} (ha : PolyU Γ a) (hm : Poly Γ m) (one : ∀ i, 1 ≤ a i) (c : ℕ)
    (blind : Indifferent same fun i => (a i, m i)) :
    Gauge Γ (fun i => (a i : ℝ) ^ (c / 2 * logb 2 (m i))) (fun i => (a i : ℝ) ^ (c / 2 * logb 2 (m i))) same := by
  refine ⟨fun i => a i ^ (c * Nat.log 2 (m i) / 2), fun i => 2 * a i ^ c,
    ⟨by poly, blind.comp fun x => x.1 ^ (c * Nat.log 2 x.2 / 2)⟩, by poly, fun i => ?_⟩
  have low : (Nat.log 2 (m i) : ℝ) ≤ logb 2 (m i) := (natLog_bounds 2 _).1
  have high : logb 2 (m i) ≤ Nat.log 2 (m i) + 1 := (natLog_bounds 2 _).2.le
  have half : c * Nat.log 2 (m i) + c ≤ c * Nat.log 2 (m i) / 2 * 2 + 2 * c := by
    obtain rfl | pos := c.eq_zero_or_pos <;> omega
  have below : ((c * Nat.log 2 (m i) / 2 : ℕ) : ℝ) ≤ c / 2 * logb 2 (m i) := by logs
  dsimp only
  generalize c * Nat.log 2 (m i) / 2 = n at *
  generalize Nat.log 2 (m i) = l, logb 2 (m i) = L at *
  have above : c / 2 * L ≤ c + n := by logs
  exact ⟨by logs [one i], by logs [one i]⟩

/-- The number `W` from `D`, `m`, `u`, `e`. -/
private theorem gauge_product {D m u e : Γ.ι → ℕ} (hD : PolyU Γ D) (hm : Poly Γ m) (hu : PolyU Γ u) (he : Poly Γ e)
    (pos : ∀ i, 1 ≤ D i ∧ 1 ≤ u i) (blind : Indifferent same fun i => (D i, m i, u i, e i)) :
    let W i : ℝ := D i ^ (2 * logb 2 (m i)) *
      ∏ j ∈ Finset.range (Nat.clog 2 (2 * u i * e i)), (min (D i) (2 ^ (j + 2) * u i) : ℕ)
    Gauge Γ W W same := by
  have factors := gauge_nat (n := fun i => ∏ j ∈ Finset.range (Nat.clog 2 (2 * u i * e i)),
    min (D i) (2 ^ (j + 2) * u i)) (by poly)
    (fun i => Finset.prod_pos fun _ _ => lt_min (pos i).1 (Nat.mul_pos (Nat.two_pow_pos _) (pos i).2))
    (blind.comp fun (D, _, u, e) => ∏ j ∈ Finset.range (Nat.clog 2 (2 * u * e)), min D (2 ^ (j + 2) * u))
  have := gauge_mul (gauge_rpow hD hm (pos · |>.1) 4 (blind.comp fun x => (x.1, x.2.1))) factors
  rwa [Nat.cast_ofNat, show (4 / 2 : ℝ) = 2 by norm_num] at this

namespace PiQuery

variable {q : Γ.ι → PiQuery} (hq : Poly Γ q) (valid : ∀ i, (q i).Valid)
  (ring : Poly Γ fun i => (q i).ring)
include valid hq ring

/-- The rank of the ring is read off its basis. -/
private theorem un_D : PolyU Γ fun i => (q i).D :=
  .of_le (by poly) ((Poly.un_const 4).un_mul ((polyU_m hq).un_pow 2)) (valid · |>.D_bounds.2)

theorem gauge_W (blind : Indifferent same fun i => ((q i).D, (q i).m, (q i).u, (q i).e)) :
    Gauge Γ (fun i => (q i).W) (fun i => (q i).W) same :=
  gauge_product (un_D hq valid ring) (polyU_m hq).toPoly (un_u hq valid) (poly_e hq)
    (fun i => have := (valid i).nonempty; ⟨(valid i).one_le_D, (valid i).left.corank_pos⟩) blind

theorem gauge_D (blind : Indifferent same fun i => ((q i).D, (q i).m ^ 2 * (q i).e)) :
    Gauge Γ (fun i => ((q i).D : ℝ) ^ logb 2 ((q i).m ^ 2 * (q i).e))
      (fun i => ((q i).D : ℝ) ^ logb 2 ((q i).m ^ 2 * (q i).e)) same := by
  have := gauge_rpow (un_D hq valid ring) (by poly) (valid · |>.one_le_D) 2 blind
  push_cast at this
  simpa using this

end PiQuery

theorem gauge_ordersW {u m : Γ.ι → ℕ} (hu : PolyU Γ u) (hm : PolyU Γ m) (pos : ∀ i, 1 ≤ u i ∧ 1 ≤ m i)
    (blind : Indifferent same fun i => (u i, m i)) :
    Gauge Γ (fun i => ordersW (u i) (m i)) (fun i => ordersW (u i) (m i)) same := by
  have := gauge_mul (gauge_rpow hu hm.toPoly (pos · |>.1) 6 blind)
    (gauge_rpow hm hm.toPoly (pos · |>.2) 5 (blind.comp fun x => (x.2, x.2)))
  norm_num at this
  exact this

theorem one_le_ordersW {u m : ℕ} (hu : 1 ≤ u) (hm : 1 ≤ m) : 1 ≤ ordersW u m := by logs [ordersW]

end QL.Exchange

namespace QL.Iso

open Matrix QL.Sharp QL.Long QL.Pair QL.Exchange
open scoped Function

private theorem add_mul_pow (C m β : ℕ) (x : ℝ) : (front 1 m + x) * β ^ C = T C 1 m β + x * T C 0 m β := by
  simp [T, add_mul]

theorem steps_le {C m β B : ℕ} {x : ℝ} (hβ : 2 ≤ β) (hB : 1 ≤ B) (hx : 0 ≤ x) :
    (front 1 m + (B + 1) * x) * β ^ C ≤ T (C + 1) 1 m β + B * x * T (C + 1) 0 m β := by
  have two : (2 : ℝ) ≤ β := mod_cast hβ
  have one : (1 : ℝ) ≤ B := mod_cast hB
  have : 0 ≤ front 1 m := by positivity
  rw [← add_mul_pow, pow_succ', ← mul_assoc]
  gcongr ?_ * _
  nlinarith [mul_nonneg hx (sub_nonneg.2 one), mul_nonneg (mul_nonneg B.cast_nonneg hx) (sub_nonneg.2 two)]

private theorem unmark_flatMap {m : ℕ} (r : List (One m)) :
    unmark (r.flatMap fun y => y.2.map .inl ++ y.1.toList.map .inr) = gather r := by
  induction r with
  | nil => rfl
  | cons y r ih =>
    obtain ⟨_ | φ, α⟩ := y <;> simp_all [unmark, gather, List.filterMap_map, List.filterMap_cons, Function.comp_def]

variable [Lagrange.Program] {𝒞 : Circuits} (h : 𝒞.Good)
include h

section
variable {S : Interface} [InterfaceCode S] {K : Task S} {ι Key : Type} [Enc Key] [Enc.Injective Key] {α : ι → Type}
  [∀ i, Enc (α i)] {x : ∀ i, α i} (key : ι → Key) {q : ι → S.Query}
  (hq : PolyT (.given x) fun i => InterfaceCode.q (q i)) (valid : ∀ i, K.Valid (q i))
include hq valid

/-- ONE program for parts (a) and (c). It forms the query once, before the sizes are computed. -/
private theorem findsOne [∀ q, Enc.Injective (S.Answer q)] {t u} (via : 𝒞.Via u t) {m : S.Query → ℕ} {X : S.Query → ℝ}
    (solves : K.Solves t (fun q => T 0 1 (m q) 1 + X q) fun q => T 0 1 (m q) 1) (hm : PolyU (.given x) fun i => m (q i))
    (pos : ∀ i, 1 ≤ m (q i)) (rank : Indifferent (Eq on key) fun i => m (q i))
    (size : Gauge ((Ctx.given x).holding fun i => InterfaceCode.q (q i)) (fun i => X (q i)) (fun i => X (q i))
      (Eq on key)) :
    ∃ᵈ (s : Source) (C₀ : ℕ), ∃ books, ∀ C ≥ C₀, ∀ i, Five.Solves s.prog books (key i) (x i) (u (q i))
      (fun β => T C 1 (m (q i)) β + X (q i) * T C 0 (m (q i)) β) (T C 1 (m (q i))) (K.eps (q i)) (K.Ok (q i))
      (K.Good (q i)) :=
  have space :=
    gauge_front (.un_const 1) (hm.le (.holding (v := fun i => InterfaceCode.q (q i)))) (fun i => ⟨le_rfl, pos i⟩) _
    (rank.comp (1, ·))
  have ⟨s, C₀, books, H⟩ := h.solvesReady key via solves (.holding hq) ⟨Computes.inp.tl, hq.2⟩ valid
    (space.add size) space fun i => le_add_of_nonneg_right (size.pos i).le
  ⟨s, C₀, books, fun C hC i => (H C hC i).mono (fun _ _ => (add_mul_pow ..).le) fun _ _ => le_rfl⟩

/-- ONE program for Theorems 40.3 (b) and 31.5: the first part takes `T₁`, each of the at most `n` rounds `X T₀`. -/
private theorem findsAll {m : S.Query → ℕ} {H : S.Query → Type} [∀ q, Enc (H q)] {ρ : Rounds S H fun q => One (m q)}
    {n : S.Query → ℕ} {X : S.Query → ℝ}
    (solves : K.SolvesInRounds ρ (fun q => T 0 1 (m q) 1) (fun q => T 0 1 (m q) 1) n X 1)
    (hm : PolyU (.given x) fun i => m (q i))
    (hn : Poly ((Ctx.given x).holding fun i => InterfaceCode.q (q i)) fun i => n (q i))
    (pos : ∀ i, 1 ≤ m (q i) ∧ 1 ≤ n (q i) ∧ 1 ≤ X (q i)) (rank : Indifferent (Eq on key) fun i => m (q i))
    (size : Gauge ((Ctx.given x).holding fun i => InterfaceCode.q (q i)) (fun i => X (q i)) (fun i => X (q i))
      (Eq on key)) {as : ∀ q, All (m q) → S.Answer q} (join : ∀ q r, as q (gather r) = ρ.join q r)
    {u : ∀ i, Alg Five.circuitSig (S.Answer (q i))} (shown : ∀ i, 𝒞.ShownInRounds ρ (q i) (u i)) :
    ∃ᵈ (s : Source₂) (C₀ : ℕ), ∃ books, ∀ C ≥ C₀, ∀ i,
      Five.SolvesAs s.prog books (key i) (x i) (u i) (as _ <| unmark ·)
        (fun β => T C 1 (m (q i)) β + n (q i) * X (q i) * T C 0 (m (q i)) β) (T C 1 (m (q i))) (K.eps (q i))
        (K.Ok (q i)) (K.Good (q i)) := by
  have space := gauge_front (.un_const 1) (hm.le (.holding (v := fun i => InterfaceCode.q (q i))))
    (fun i => ⟨le_rfl, (pos i).1⟩) _ (rank.comp (1, ·))
  obtain ⟨s, C₀, books, H⟩ := h.solvesInRounds key solves (.holding hq) ⟨Computes.inp.tl, hq.2⟩ valid space space size
    (.one _) (fun i => ⟨T_zero .. ▸ one_le_T_zero, le_rfl, (pos i).2.2⟩) hn
    (w := fun _ y => y.2.map .inl ++ y.1.toList.map .inr) (by poly) (output := fun _ l => as _ (unmark l))
    (fun _ r => unmark_flatMap r ▸ join _ r) shown
  refine ⟨s, C₀ + 1, books, fun C hC i => ?_⟩
  obtain ⟨C, rfl⟩ := Nat.exists_eq_add_one.2 ((Nat.succ_pos _).trans_le hC)
  exact (H C (by omega) i).mono
    (fun β hβ _ => steps_le (by omega) (pos i).2.1 (zero_le_one.trans (pos i).2.2))
    (fun β hβ => T_mono (C := C) C.le_succ le_rfl le_rfl le_rfl (by omega)) (fun _ => id) fun _ => And.right

end

/-- Theorem 40.3 (a) on the trusted machine; the first sentences of (a) and (c) are `twoGroups`. -/
theorem exists_flagIsometries : ∃ᵈ (s : Source) (C₀ : ℕ), ∀ C ≥ C₀, FlagIsometries s.prog C := by
  let ι := {i : Σ x : PiData, List (Matrix (Fin x.m) (Fin x.m) ℤ) // flagTask.Valid ⟨i.1.query, flagOfBases i.2⟩}
  let x (i : ι) := (i.1.1.G, i.1.1.G', i.1.1.Z, i.1.1.Z', i.1.1.e, i.1.1.V, i.1.1.ε, i.1.2)
  have last := (Poly.given (x := x)).snd.snd.snd.snd.snd.snd
  have hx := (PiData.of_input (Γ := .given x) (x := (·.1.1)) .given last.fst).mk last.snd
  have hm := PiData.polyU_m hx.fst
  have hq := PiData.poly_query hx.fst (·.2.1)
  let q (i : ι) : FlagQuery := ⟨i.1.1.query, flagOfBases i.1.2⟩
  have both : Poly (.given x) fun i => (q i, (q i).prepared) :=
    hq.share fun query => (FlagQuery.poly_of query (poly_flagOfBases hm hx.snd (·.2.1.right) (·.2.2)).weaken).mk
      (PiQuery.poly_prepared query (·.1.2.1))
  obtain ⟨_, any⟩ := h.solves_any
  obtain ⟨s, C₀, books, H⟩ := findsOne h (fun i : ι => (i.1.1.query.D, i.1.1.m, i.1.1.query.u, i.1.1.e))
    (S := flagSig) (q := q) both (·.2) Circuits.via_reduction
    (solves_reduction h.solves_hull any) hm (·.2.1.pos) (fun _ _ e => congrArg (·.2.1) e)
    (PiQuery.gauge_W (FlagQuery.poly_toPiQuery both.held.fst) (·.2.1) both.held.snd.snd fun _ _ => id)
  exact ⟨s, C₀, fun C hC => ⟨books, fun x V' valid flag => H C hC ⟨⟨x, V'⟩, valid, flag⟩⟩⟩

/-- Theorem 40.3 (c) on the trusted machine. -/
theorem exists_residueIsometries : ∃ᵈ (s : Source) (C₀ : ℕ), ∀ C ≥ C₀, ResidueIsometries s.prog C := by
  let ι := {i : Σ x : PiData, Matrix (Fin x.m) (Fin x.m) ℤ // residueTask.Valid ⟨i.1.query, ratM i.2⟩}
  let x (i : ι) := (i.1.1.G, i.1.1.G', i.1.1.Z, i.1.1.Z', i.1.1.e, i.1.1.V, i.1.1.ε, i.1.2)
  have last := (Poly.given (x := x)).snd.snd.snd.snd.snd.snd
  have hx := (PiData.of_input (Γ := .given x) (x := (·.1.1)) .given last.fst).mk last.snd
  have hq := PiData.poly_query hx.fst (·.2.1)
  let q (i : ι) : Exchange.ResidueQuery := ⟨i.1.1.query, ratM i.1.2⟩
  have both : Poly (.given x) fun i => (q i, (q i).prepared) :=
    hq.share fun query => (ResidueQuery.poly_of query hx.snd.matrix_intCast.weaken).mk
      (PiQuery.poly_prepared query (·.1.2.1))
  obtain ⟨_, any⟩ := h.solves_any
  obtain ⟨s, C₀, books, H⟩ := findsOne h (fun i : ι => (i.1.1.query.D, i.1.1.m, i.1.1.query.u, i.1.1.e))
    (S := Exchange.residueSig) (q := q) both (·.2) Circuits.via_residue (solves_residue h.solves_hull any)
    (PiData.polyU_m hx.fst) (·.2.1.pos) (fun _ _ e => congrArg (·.2.1) e)
    (PiQuery.gauge_D (ResidueQuery.poly_toPiQuery both.held.fst) (·.2.1) both.held.snd.snd
      fun _ _ same => congrArg (fun (D, m, _, e) => (D, m ^ 2 * e)) same)
  exact ⟨s, C₀, fun C hC => ⟨books, fun x Θ valid θ induces => (H C hC ⟨⟨x, Θ⟩, valid, θ, induces⟩).mono
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ ok => ok θ induces) fun _ good => good θ induces⟩⟩

/-- Theorem 40.3 (b) on the trusted machine. -/
theorem exists_allPiIsometries : ∃ᵈ (s : Source₂) (C₀ : ℕ), ∀ C ≥ C₀, AllPiIsometries s.prog C := by
  let ι := {x : PiData // x.query.Valid}
  let input (x : ι) := (x.1.G, x.1.G', x.1.Z, x.1.Z', x.1.e, x.1.V, x.1.ε)
  have hx := PiData.of_input (Γ := .given input) (x := (·.1)) .given
    (Poly.given (x := input)).snd.snd.snd.snd.snd.snd
  have hq := PiData.poly_query hx (·.2)
  have both : Poly (.given input) fun x => (x.1.query, x.1.query.prepared, x.1.query.fixed) :=
    hq.share fun query => query.mk (PiQuery.poly_preparedAll query (·.1.2))
  obtain ⟨_, any⟩ := h.solves_any
  obtain ⟨s, C₀, books, H⟩ :=
    findsAll h (S := isomsSig) (fun x : ι => (x.1.query.D, x.1.m, x.1.query.u, x.1.e)) (q := (·.1.query)) both (·.2)
    (solves_isometries h.solves_hull any) (PiData.polyU_m hx) (PiQuery.poly_bound both.held.fst (·.2))
    (fun x => ⟨x.2.pos, Nat.one_le_two_pow, x.2.one_le_W⟩) (fun _ _ e => congrArg (·.2.1) e)
    (PiQuery.gauge_W both.held.fst (·.2) both.held.snd.fst.snd fun _ _ => id)
    (as := fun _ => id) (fun _ _ => rfl) fun _ _ _ _ first later _ _ => shown_isomRounds first later
  exact ⟨s, C₀, fun C hC => ⟨books, fun x valid => (H C hC ⟨x, valid⟩).mono (fun _ _ _ => le_rfl)
    (fun _ _ => le_rfl) fun _ ok => ⟨ok.isom, ok.distinct, ok.mem⟩⟩⟩

omit h in
theorem ordersInput_valid (q : {q : OrdersQuery // ordersTask.Valid q}) :
    q.1.toPi.Valid ∧ 1 ≤ q.1.toPi.u ∧ 1 ≤ q.1.m :=
  have ⟨_, _, shape⟩ := q.2
  ⟨shape.valid_toPi, shape.pos.trans shape.u_toPi.ge, shape.valid_toPi.pos⟩

omit h in
/-- The input of Theorem 31.5 gives the rank, the query of Theorem 40.3 and what is prepared for it. -/
theorem poly_ordersInput :
    let x (q : {q : OrdersQuery // ordersTask.Valid q}) := (q.1.G, q.1.G', q.1.Z, q.1.Z', q.1.ε)
    PolyU (.given x) (·.1.m) ∧ Poly (.given x) fun q => (q.1, q.1.toPi, q.1.toPi.prepared, q.1.toPi.fixed) := by
  intro x
  have input := Poly.given (x := x)
  have hm := input.fst.enum_of_matrix.un
  have hq : Poly (.given x) (·.1) := OrdersQuery.poly_of hm input.fst input.snd.fst input.snd.snd.fst
    input.snd.snd.snd.fst input.snd.snd.snd.snd
  exact ⟨hm, (OrdersQuery.poly_toPi hq (·.2)).share fun call =>
    hq.weaken.mk (call.mk (PiQuery.poly_preparedAll call fun p => (ordersInput_valid p.1).1))⟩

/-- Theorem 31.5 on the trusted machine. -/
theorem exists_moduleIsometries : ∃ᵈ (s : Source₂) (C₀ : ℕ), ∀ C ≥ C₀, ModuleIsometries s.prog C := by
  let ι := {q : OrdersQuery // ordersTask.Valid q}
  obtain ⟨hm, both⟩ := poly_ordersInput
  have v (q : ι) := (ordersInput_valid q).1
  have pos (q : ι) := (ordersInput_valid q).2
  have call := both.held.snd.fst
  obtain ⟨_, any⟩ := h.solves_any
  obtain ⟨s, C₀, books, H⟩ :=
    findsAll h (S := ordersSig) (fun q : ι => (q.1.m, q.1.toPi.u)) (q := (·.1)) both (·.2)
    (solves_orders h.solves_hull any) hm (PiQuery.poly_bound call v)
    (fun q => ⟨(pos q).2, Nat.one_le_two_pow, one_le_ordersW (pos q).1 (pos q).2⟩)
    (fun _ _ e => congrArg (·.1) e)
    (gauge_ordersW (PiQuery.un_u call v) (hm.le .holding) pos fun _ _ => congrArg Prod.swap)
    (as := fun _ => id) (fun _ _ => rfl) fun _ _ _ _ first later _ _ => shown_ordersRounds first later
  refine ⟨s, C₀, fun C hC => ⟨books, fun u a q hu hm hG hG' hZ hZ' hε => ?_⟩⟩
  have shape : q.Shape u a :=
    ⟨hu, hm, hG, hG', hZ, hZ', hε⟩
  obtain rfl := shape.u_toPi
  exact (H C hC ⟨q, _, _, shape⟩).mono (fun _ _ _ => by simp only [ordersW, flagBound, mul_assoc]; rfl)
    (fun _ _ => le_rfl) (fun _ => id)
    fun _ ⟨P, generates, finite, two, cosets⟩ => ⟨P, generates, ⟨P, rfl, finite, two⟩, cosets⟩

end QL.Iso
