/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Prepare.Regev.Trial
import QL.Quantum.Built.Prepare.Regev.Calls
import QL.Quantum.Staged.Written.Applied
public import QL.P01.LongCircuits.Trials
import QL.Quantum.Staged.Long.CTrial
import QL.Quantum.Staged.Long.Held
public import QL.P01.Ball.Decoder.Main
public import QL.P01.Ball.Decoder.Sorting
import QL.Quantum.Stages.Rules.Forms

/-! # The list decoders as circuits, over any decomposition circuit; samples from a list decoder

Proposition 27.1 (a) with the output law of (b), Corollary 27.2, Construction 28.3, Proposition 28.4 (`WideStaged`).

The number `q` is not bounded by a polynomial in `β`. The executions of the decomposition circuit follow one another;
the points that they yield lie in a row of cells, where they are sorted by the network and stay
(`QL/P01/Ball/Decoder/Sorting`). -/

public section

namespace QL.Ball

open Matrix QL.Decoder QL.Sieve F2 QL.Regev QL.Network

section
variable {m n : ℕ} (G W : Matrix (Fin m) (Fin m) ℤ) (t : Fin m → ℚ)

/-- The output of `R` is a sorted subset of `S`; with probability at least `1 - ε` it is `S`. -/
@[expose] def Listing {α : Type} [Enc α] (R : Trial (List α)) (S : Set α) (ε : ℝ) : Prop :=
  ∃ μ, R.HasLaw μ ∧ Lists μ S ε

variable {G W t} in
/-- The output of Proposition 27.1, for any circuit with the properties of that of Theorem 5.2; its distribution is
`listLaw`. -/
theorem listing_listTrial {ε τ Rsq : ℚ} (hG : Matrix.PosDef G) (hW : IsGsDual G W Rsq) (h₀ : 0 < τ) (h₁ : τ ≤ 1 / 2)
    (hε : 0 < ε) {units}
    {μ : (J χ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) → PMF (List (Submodule ℤ (Fin (m + 1) → ℤ)))} :
    let C := choice (listDen m τ Rsq) τ G W t
    (∀ j < listDen m τ Rsq, let μ := μ (C.gram G W j) (C.dual G W j)
      (∀ K, (units K (C.gram G W j) (C.dual G W j)).HasLaw (pooled K μ)) ∧
      (∀ l ∈ μ.support, UnitsOk (C.gram G W j) l) ∧ 3 / 4 ≤ μ.prob {l | UnitsAll (C.gram G W j) l}) →
      Listing (listTrial G W t units ε τ Rsq) (errors G (1 - τ) t) ε := by
  intro _ h
  choose has ok all using h
  refine ⟨_, .knowing (hasLaw_choosing ?_), lists_listLaw (units := μ) hG hW h₀ h₁ hε fun j => all j j.2⟩
  let C := choice (listDen m τ Rsq) τ G W t
  let retained j L := retain G (1 - τ) ((List.filterMap generator L).map (C.cand G W j))
  have block (j : Fin (listDen m τ Rsq)) := Choice.hasLaw_latticeTrial (C := C) (j := j)
    (units := fun x J χ => (units (Decoder.runs (ε / listDen m τ Rsq)) J χ).bind
      ((C.held G W).candTrial x (retain G (1 - τ))))
    ((has j j.2 _).bind_pure (f := retained j) fun _ => .knowing (.knowing (.returning _)))
  have sorted := hasLaw_listing (f := id) (work := sorting _) mat_sorting row_sorting (fun _ => isRow_of_places)
    ((Trial.HasLaw.each block).map (places (listWidth m ε τ Rsq)))
  unfold pooled at sorted
  rw [← PMF.map_pi, ← PMF.map_pi, PMF.map_map, PMF.map_map, PMF.map_map] at sorted
  rw [listLaw, found, PMF.map_map]
  refine Eq.mp (congrArg _ (PMF.map_congr_support fun L hL => tidy_congr fun z => ?_)) sorted
  have fits (j : Fin (listDen m τ Rsq)) : (retained j (List.ofFn (L j)).flatten).length ≤ listWidth m ε τ Rsq := by
    refine (List.length_filter_le ..).trans ((List.length_map _).trans_le ((List.length_filterMap_le ..).trans ?_))
    exact length_of_mem_pooled ((PMF.mem_support_map_iff ..).2 ⟨L j, PMF.mem_support_pi.1 hL j, rfl⟩)
      fun l mem => ((ok j j.2 l mem).length_le_card ((good_listDen t hG hW h₀ h₁).isForm j hG)).trans_eq
        (Fintype.card_fin _)
  simp only [List.mem_flatMap, List.mem_range, cands, retain, passing, List.mem_filter, List.mem_flatten,
    List.mem_ofFn]
  constructor
  · rintro ⟨k, -, member⟩
    obtain ⟨inside, found⟩ := mem_of_places member
    obtain ⟨point, near⟩ := List.mem_filter.1 found
    exact ⟨⟨_, ⟨⟨_, inside⟩, rfl⟩, point⟩, near⟩
  · rintro ⟨⟨_, ⟨j, rfl⟩, point⟩, near⟩
    obtain ⟨k, hk, -, placed⟩ := exists_places fits (i := j) (List.mem_filter.2 ⟨point, near⟩)
    exact ⟨k, hk, placed⟩

variable {G W t} in
theorem length_of_listTrial {units ε τ Rsq l} (hl : (listTrial G W t units ε τ Rsq).Occurs l) :
    l.length ≤ listDen m τ Rsq * listWidth m ε τ Rsq := by
  rw [listTrial, Trial.occurs_knowing] at hl
  exact length_of_listing (f := id) (work := sorting _) mat_sorting row_sorting (fun _ => isRow_of_places)
    (occurs_choosing hl)

variable {G W t} in
theorem keepsPlaces_listTrial {units ε τ Rsq} :
    KeepsPlaces (listDen m τ Rsq * listWidth m ε τ Rsq) (listTrial G W t units ε τ Rsq) := by
  iterate 7 refine .knowing ?_
  exact keepsPlaces_listing

variable {G} {w : Fin (2 * m + 1) → Fin m → ℚ} {R : Trial (Fin (2 * m + 1) → List (Fin m → ℚ))}

variable (G w) in
/-- The places after the shifts and the tests. -/
private def retained (n : ℕ) (x : ℕ → List (Fin m → ℚ)) (k : ℕ) : List (Fin m → ℚ) :=
  if k < (2 * m + 1) * n then
    passing (ratM G, 1) (if k < (2 * m + 1) * n then (x k).map (· - w (.ofNat _ (k / n))) else [])
  else []

private theorem isRow_retained {x} (occurs : (R.map (places n)).Occurs x) :
    IsRow ((2 * m + 1) * n) (retained G w n x) :=
  ((isRow_of_places occurs).visit (f := fun k => List.map (· - w (.ofNat _ (k / n))))
    fun _ _ => (List.length_map _).le).visit (f := fun _ => passing (ratM G, 1)) fun _ _ => List.length_filter_le ..

variable {t} {dec : (Fin m → ℚ) → Trial (List (Fin m → ℚ))}

/-- The output of Corollary 27.2, for any list decoder up to distance `1 - 1/(10 m)` that returns at most `n` points;
its distribution is `oneLaw`. -/
theorem listing_oneTrial (hG : Matrix.PosDef G) (hm : 1 ≤ m) {ε : ℚ} (h : ∀ k : Fin (2 * m + 1),
      Listing (dec (t + shifts G k)) (errors G (1 - 1 / (10 * m)) (t + shifts G k)) (ε / (2 * m + 1) : ℚ))
    (short : ∀ t l, (dec t).Occurs l → l.length ≤ n) : Listing (oneTrial G t n dec) (errors G 1 t) ε := by
  choose μ has found using h
  refine ⟨_, ?_, lists_oneLaw (dec := fun t => (dec t).law) hG hm fun k => by simpa [(has k).law_eq] using found k⟩
  have lists := Trial.HasLaw.each fun k => Trial.HasLaw.knowing (has k).law
  have sorted := hasLaw_listing (work := fun D => sorting _ (visit (fun _ => passing (ratM G, 1)) ((2 * m + 1) * n)
      (visit (fun k => List.map (· - shifts G (Fin.ofNat (2 * m + 1) (k / n)))) ((2 * m + 1) * n) D)))
    (mat_sorting.trans (mat_visit.trans mat_visit)) row_sorting
    (fun _ => isRow_retained (w := fun k => shifts G k)) (lists.map (places n))
  rw [PMF.map_map] at sorted
  iterate 6 refine .knowing ?_
  refine Eq.mp (congrArg _ (PMF.map_congr_support fun x hx => tidy_congr fun z => ?_)) sorted
  have fits k := short _ _ (Trial.occurs_knowing.1 (Trial.occurs_each (lists.mem_support.1 hx) k))
  simp only [List.mem_flatMap, List.mem_range, retain, passing, one_pow, List.mem_filter, List.mem_flatten,
    List.mem_ofFn]
  constructor
  · rintro ⟨k, hk, member⟩
    simp only [retained, hk, ite_true, passing, List.mem_filter, List.mem_map] at member
    obtain ⟨⟨y, placed, rfl⟩, near⟩ := member
    obtain ⟨inside, found⟩ := mem_of_places placed
    exact ⟨⟨_, ⟨⟨_, inside⟩, rfl⟩, List.mem_map.2 ⟨y, found, by simp [Nat.mod_eq_of_lt inside]⟩⟩, near⟩
  · rintro ⟨⟨_, ⟨i, rfl⟩, member⟩, near⟩
    obtain ⟨y, found, rfl⟩ := List.mem_map.1 member
    obtain ⟨k, hk, block, placed⟩ := exists_places fits found
    refine ⟨k, hk, ?_⟩
    simp only [retained, hk, ite_true, passing, List.mem_filter, List.mem_map]
    exact ⟨⟨y, placed, by simp [block]⟩, near⟩

theorem length_of_oneTrial {l} (hl : (oneTrial G t n dec).Occurs l) : l.length ≤ (2 * m + 1) * n := by
  simp only [oneTrial, Trial.occurs_knowing] at hl
  exact length_of_listing (R := (Trial.each (2 * m + 1) fun k => .knowing (t + shifts G k) dec).map (places n))
    (work := fun D => sorting _ (visit _ _ (visit _ _ D))) (mat_sorting.trans (mat_visit.trans mat_visit))
    row_sorting (fun _ => isRow_retained (w := fun k => shifts G k)) hl

theorem keepsPlaces_oneTrial : KeepsPlaces ((2 * m + 1) * n) (oneTrial G t n dec) := by
  iterate 6 refine .knowing ?_
  exact keepsPlaces_listing

end

variable {Q : QCtx} (hQ : Q.Fine) {m β N W : Q.par.ι → ℕ} {ε τ Rsq : Q.par.ι → ℚ} (hm : PolyU Q.par m)
  (hβ : PolyU Q.par β) (hε : Poly Q.par ε) (hτ : Poly Q.par τ) (hR : Poly Q.par Rsq)
  {G X : ∀ j, Matrix (Fin (m (Q.π j))) (Fin (m (Q.π j))) ℤ} {t : ∀ j, Fin (m (Q.π j)) → ℚ} (hG : Poly Q.all G)
  (hX : Poly Q.all X) (ht : Poly Q.all t)

include hm hε hτ hR in
theorem un_listWidth : PolyU Q.par fun i => listWidth (m i) (ε i) (τ i) (Rsq i) :=
  have hq := (Poly.listDen hm.toPoly hτ hR).rat_natCast
  (((Brief.of_poly hε).div (.of_poly hq)).resize (hε.rat_div hq)).un_runs.un_mul hm.un_succ

include hm hε hR in
theorem poly_oneWidth : Poly Q.par fun i => oneWidth (m i) (ε i) (Rsq i) := by
  poly [un_listWidth, Poly.tenth, Poly.div_shifts, oneWidth]

include hm hε hR in
/-- If `q` is polynomial, so is the number of places in Corollary 27.2. -/
theorem pbd_onePlaces (hq : PBd Q.par fun i => listDen (m i) (1 / (10 * m i)) (Rsq i)) :
    PBd Q.par fun i => (2 * m i + 1) * oneWidth (m i) (ε i) (Rsq i) := by
  poly [un_listWidth, Poly.tenth, Poly.div_shifts, oneWidth]

variable (Q m G t) in
/-- The number `k ≤ 2 m` and the target `t + w` for the `k`-th shift `w` are given. -/
abbrev targets : QCtx :=
  (Q.extPar (fun _ => ℕ) fun i k => k < 2 * m i + 1).ext _ fun p x => x = t p.1 + shifts (G p.1) p.2.1

theorem poly_targets : Poly (targets Q m G t).all fun p => t p.1.1 + shifts (G p.1.1) p.1.2.1 :=
  Poly.var.congr fun p => p.2.2

variable (h : ∀ j, Data (β (Q.π j)) (Rsq (Q.π j)) (G j) (X j) (t j))
include hQ hm hβ hG ht h

include hε hτ hR hX in
/-- Step 2 of Proposition 27.1 on inputs as in `Data` and `Slack`, with any decomposition circuit of size `N poly(β)`
and space `W poly(β)`: `q poly(β)` executions, places and comparisons. -/
theorem _root_.QL.RTrial.listTrial [Extra] (slack : ∀ j, Slack (β (Q.π j)) (τ (Q.π j))) (hW : Poly Q.par W)
    {units : ∀ j, ℕ → (J χ : Matrix (Fin (m (Q.π j) + 1)) (Fin (m (Q.π j) + 1)) ℤ) →
      Trial (List (Submodule ℤ (Fin (m (Q.π j) + 1) → ℤ)))} :
    let q i := listDen (m i) (τ i) (Rsq i)
    let n i := q i * listWidth (m i) (ε i) (τ i) (Rsq i)
    (∀ {K}, PolyU Q.par K → (lattices Q m q τ G X t).Fine → CTrial (lattices Q m q τ G X t) (fun p => N p.1)
      (fun p => W p.1) fun p => units p.1.1 (K (Q.π p.1.1)) p.2.1.1 p.2.1.2) →
    RTrial Q (fun i => q i * (N i + 1)) (fun i => W i + q i) n
      (fun j => listTrial (G j) (X j) (t j) (units j) (ε (Q.π j)) (τ (Q.π j)) (Rsq (Q.π j)))
      fun j => inRow (n (Q.π j)) := by
  intro q n circ
  have hq := Poly.listDen hm.toPoly hτ hR
  have hK := (((Brief.of_poly hε).div (.of_poly hq.rat_natCast)).resize (hε.rat_div hq.rat_natCast)).un_runs
  have hw := un_listWidth hm hε hτ hR
  have radius := hQ.ok.poly (((Poly.const 1).rat_sub hτ).rat_pow (.const (UnaryNumber.mk 2)))
  have bits := (hm.un_instBits hβ).bd
  have given : (lattices Q m q τ G X t).Fine := (hQ.extPar ..).ext
    (.of_le (hQ.ok.pbd bits).weaken fun p _ e => e ▸ (h p.1).leafCount_lattice_le (slack p.1) p.2.2)
  have data : Poly Q.all fun j => (ratM (G j), (1 - τ (Q.π j)) ^ 2) := hG.matrix_intCast.mk radius
  unfold Ball.listTrial
  refine .knowing hQ data fun small test => ?_
  have held := hQ.ext small
  refine CTrial.found held hm hq hG.weaken hX.weaken ht.weaken (h ·.1 |>.form) (h ·.1 |>.short.det_ne) bits
    (fun j _ => (h j.1).leafCount_lattice_le (slack j.1)) hτ (fun _ => sqrtUp_pos _) (N := N) (V := W)
    (units := fun j => units j.1 _)
    (fun fine => (circ hK given).via fine (φ := fun p => ⟨⟨p.1.1.1, p.1.2⟩, p.2⟩) ⟨fun _ => rfl, .refl,
      (Ctx.Le.refl.ext.ext.ext.cut Poly.var.weaken fun p => p.1.2.2).cut .var fun p => p.2.2⟩)
    (inside := fun j H x R => R.bind (H.candTrial x (retain (G j.1) (1 - τ (Q.π j.1))))) ?_
    (finish := fun j _ lists => listing (n (Q.π j.1))
      (lists.map (places (listWidth (m (Q.π j.1)) (ε (Q.π j.1)) (τ (Q.π j.1)) (Rsq (Q.π j.1)))))
      (sorting (n (Q.π j.1)))) ?_
  · intro Γ φ l lt hφ Q' C R fine known point executed
    exact .candTrial hW.weaken (fine.ok.poly hm.weaken) known point
      (.passing (test.le hφ).weaken .var) executed
  · intro Γ φ hφ Q' C H R fine _ rounds
    have placed := RTrial.places (Q := Q') (R := R) fine hq hw.toPoly hW (.spread rounds hw.weaken)
    exact (placed.sorting (work := fun _ D => D) (fun _ _ => isRow_of_places) (.start placed fun _ _ => isRow_of_places)
      (fun _ => rfl) (f := fun _ => id) fun _ => rfl).absorbSpace (hW.nat_add hq) (hw.bd.add (.const 1))
      fun _ => by nlinarith

omit hG ht in
private theorem bits_target : ∃ b, PBd Q.all b ∧ ∀ j k, leafCount (t j + shifts (G j) k) ≤ b j :=
  ⟨_, hQ.ok.pbd (hm.un_oneBits hβ).bd, fun j k => (Nat.le_add_left ..).trans
    ((Nat.le_add_left ..).trans ((h j).shifts k).bits)⟩

omit hG ht in
theorem fine_targets [Extra] : (targets Q m G t).Fine :=
  have ⟨_, bound, le⟩ := bits_target hQ hm hβ h
  (hQ.extPar ..).ext (.of_le bound.weaken fun _ _ e => e ▸ le ..)

section One
variable [Extra] {n : Q.par.ι → ℕ} (hW : Poly Q.par W) (hn : Poly Q.par n)
  {dec : ∀ j, (Fin (m (Q.π j)) → ℚ) → Trial (List (Fin (m (Q.π j)) → ℚ))}
  (circ : RTrial (targets Q m G t) (fun p => N p.1) (fun p => W p.1) (fun p => n p.1)
    (fun p => dec p.1.1 (t p.1.1 + shifts (G p.1.1) p.1.2.1)) fun p => inRow (n (Q.π p.1.1)))
include hW hn circ

omit hG in
/-- The executions, the shifts `w` being known. -/
private theorem rtrial_lists (held : Poly Q.all fun j (k : Fin (2 * m (Q.π j) + 1)) => shifts (G j) k) :
    RTrial Q (fun i => (2 * m i + 1) * N i) W (fun i => (2 * m i + 1) * n i) (fun j => (Trial.each (2 * m (Q.π j) + 1)
      fun k => .knowing (t j + shifts (G j) k) (dec j)).map (places (n (Q.π j)))) fun _ => id := by
  obtain ⟨_, bound, le⟩ := bits_target hQ hm hβ h
  have count : PolyU Q.par fun i => 2 * m i + 1 := by poly
  have fine := hQ.extPar (fun _ => ℕ) fun i k => k < 2 * m i + 1
  have index : Poly (Q.extPar (fun _ => ℕ) fun i k => k < 2 * m i + 1).all
      fun p => (⟨p.2.1, p.2.2⟩ : Fin (2 * m (Q.π p.1) + 1)) := .fin_mk .var
  have target : Poly (Q.extPar (fun _ => ℕ) fun i k => k < 2 * m i + 1).all fun p => t p.1 + shifts (G p.1) p.2.1 :=
    .resize (ht.weaken.pi_add (held.weaken.app index) (by poly)) (bound.weaken.of_le fun _ => le ..)
  have once : RTrial (Q.extPar (fun _ => ℕ) fun i k => k < 2 * m i + 1) (fun p => N p.1) (fun p => W p.1)
      (fun p => n p.1) (fun p => .knowing (t p.1 + shifts (G p.1) p.2.1) (dec p.1)) fun p => inRow (n (Q.π p.1)) :=
    .knowing fine target fun small known => circ.via (fine.ext small) (φ := fun p => ⟨p.1, _, rfl⟩)
      ⟨fun _ => rfl, .refl, Ctx.Le.refl.ext.cut known fun _ => rfl⟩
  obtain ⟨_, factor, fits⟩ := circ.fits
  obtain ⟨p, hp, uniform⟩ := factor.of_ext ((Small.nat_le count.toPoly).mono fun _ _ => le_of_lt)
  have room i : n i ≤ p i * (W i + 1) :=
    (fits ⟨i, 0, Nat.succ_pos _⟩).2.trans (Nat.mul_le_mul_right _ (uniform ..))
  refine ((RTrial.places (R := fun j k => .knowing (t j + shifts (G j) k) (dec j)) hQ count.toPoly hn hW once).absorb
    count.bd fun i => ?_).absorbSpace hW ((count.bd.mul hp).add (.const 1)) fun i => by nlinarith [room i]
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

omit hG in
/-- Step 2 of Corollary 27.2, the form over `ℚ` and the shifts `w` being known. -/
private theorem rtrial_points (form : Poly Q.all fun j => ratM (G j))
    (held : Poly Q.all fun j (k : Fin (2 * m (Q.π j) + 1)) => shifts (G j) k) :
    RTrial Q (fun i => (2 * m i + 1) * N i) W (fun i => (2 * m i + 1) * n i) (fun j =>
      let places := (2 * m (Q.π j) + 1) * n (Q.π j)
      listing places ((Trial.each (2 * m (Q.π j) + 1) fun k => .knowing (t j + shifts (G j) k) (dec j)).map
        (Network.places (n (Q.π j)))) fun D => sorting places (visit (fun _ => passing (ratM (G j), 1)) places (visit
          (fun k => List.map (· - shifts (G j) (Fin.ofNat (2 * m (Q.π j) + 1) (k / n (Q.π j))))) places D)))
      fun j => inRow ((2 * m (Q.π j) + 1) * n (Q.π j)) := by
  have count : PolyU Q.par fun i => 2 * m i + 1 := by poly
  have lists := rtrial_lists hQ hm hβ ht h hW hn circ held
  have block : Poly (Q.extPar (fun _ => ℕ) fun i s => s < (2 * m i + 1) * n i).all
      fun p => Fin.ofNat (2 * m (Q.π p.1) + 1) (p.2.1 / n (Q.π p.1)) :=
    .fin_mk ((Poly.var.nat_div (hQ.ok.poly hn).weaken).nat_mod (hQ.ok.poly count.toPoly).weaken)
  have points := (Worked.start lists fun _ _ => isRow_of_places).visit
    (f := fun j k => List.map (· - shifts (G j) (Fin.ofNat (2 * m (Q.π j) + 1) (k / n (Q.π j)))))
    (Poly.var.list_map (Poly.var.pi_sub (held.weaken.app block).weaken⁺ (Poly.var.fst.rat_sub Poly.var.snd)))
    fun _ _ _ => (List.length_map _).le
  have test : Poly Q.all fun j => (ratM (G j), (1 : ℚ)) := form.mk (.const _)
  have tested := points.visit (f := fun j _ => passing (ratM (G j), 1)) (.passing test.weaken⁺ .var)
    fun _ _ _ => List.length_filter_le ..
  exact lists.sorting (work := fun p D => visit _ _ (visit _ _ D)) (fun _ _ => isRow_of_places) tested
    (fun _ => mat_visit.trans mat_visit) (f := fun j => retained (G j) (fun k => shifts (G j) k) (n (Q.π j)))
    fun _ => rfl

omit hβ ht hW hn circ in
/-- Step 1 of Corollary 27.2: each value is computed from the qubits that hold the earlier ones. -/
private theorem rtrial_shifts {X Y : Q.all.ι → Type} [∀ j, Enc (X j)] {ρ : ∀ j, Y j → ℕ → X j}
    {next : ∀ j, Matrix (Fin (m (Q.π j))) (Fin (m (Q.π j))) ℚ → (Fin (2 * m (Q.π j) + 1) → Fin (m (Q.π j)) → ℚ) →
      Trial (Y j)}
    (rest : ∀ {Γ : Ctx} {φ : Γ.ι → Q.all.ι}, Γ.Le Q.all φ →
      let Q' : QCtx := ⟨Q.par, Γ, fun p => Q.π (φ p)⟩
      let u p (k : Fin (2 * m (Q'.π p) + 1)) := shifts (G (φ p)) k
      Q'.Fine → (Poly Γ fun p => ratM (G (φ p))) → Poly Γ u →
        RTrial Q' N W n (fun p => next (φ p) (ratM (G (φ p))) (u p)) fun p => ρ (φ p)) :
    RTrial Q N W n (fun j => .knowing (ratM (G j)) fun A => .knowing (gsCoef A, gsSq A) fun e =>
      .knowing (fun i => 8 * ⌈4 * m (Q.π j) * e.2 i⌉₊) fun D =>
      .knowing (fun i => sqrtUp (D i ^ 2 / (4 * m (Q.π j) * e.2 i))) fun k =>
      .knowing (fun i => (k i / D i : ℚ) • e.1 i) fun w =>
      .knowing (fun k : Fin (2 * m (Q.π j) + 1) => signed w k) (next j A)) ρ := by
  refine .knowing hQ hG.matrix_intCast fun small form => ?_
  have fine := hQ.ext small
  refine .knowing fine (form.gsVectors (fun _ => gsSq_ne_zero (h _).form.map_intCast)) fun small e => ?_
  replace fine := fine.ext small
  refine .knowing fine (.shiftDen (fine.ok.poly hm) e.snd) fun small D => ?_
  replace fine := fine.ext small
  refine .knowing fine (.shiftNum (fine.ok.poly hm) e.snd.weaken D) fun small k => ?_
  replace fine := fine.ext small
  refine .knowing fine (.shiftVec (fine.ok.poly hm) e.fst.weaken⁺ D.weaken k) fun small w => ?_
  replace fine := fine.ext small
  refine .knowing fine (.signed (fine.ok.poly hm) w) fun small held => ?_
  exact rest Ctx.Le.refl.ext⁺ (fine.ext small) form.weaken⁺ held

/-- Corollary 27.2, with any circuit of size `N poly(β)` and `n` places in the place of that of Proposition 27.1. -/
theorem _root_.QL.RTrial.oneTrial : RTrial Q (fun i => (2 * m i + 1) * N i) W (fun i => (2 * m i + 1) * n i)
    (fun j => oneTrial (G j) (t j) (n (Q.π j)) (dec j)) fun j => inRow ((2 * m (Q.π j) + 1) * n (Q.π j)) := by
  unfold Ball.oneTrial
  refine rtrial_shifts hQ hm hG h ?_
  intro Γ φ hφ Q' u fine form held
  exact rtrial_points fine hm hβ (ht.le hφ) (fun _ => h _) hW hn (dec := fun p => dec (φ p))
    (circ.via (fine_targets fine hm hβ fun _ => h _) (φ := fun p => ⟨⟨φ p.1.1, p.1.2⟩, p.2⟩)
      ⟨fun _ => rfl, .refl, (hφ.ext.ext.cut Poly.var.weaken fun p => p.1.2.2).cut .var fun p => p.2.2⟩) form held

end One

omit hQ hm hβ hG ht h

/-- PAPER. Construction 28.3: `𝒞` executes `𝒞₀` and returns the element of least norm of its output, if there is exactly
one (`nearest_eq_some_iff`). -/
theorem hasLaw_nearestTrial {m : ℕ} (H : Matrix (Fin m) (Fin m) ℚ) {C₀ : Trial (List (Fin m → ℚ))}
    {μ : PMF (List (Fin m → ℚ))} (h : C₀.HasLaw μ) : (nearestTrial H C₀).HasLaw (μ.map (nearest H)) :=
  (h.map _).shown _

section
variable {q : Wide} {W : Type} [Fintype W] [DecidableEq W] [Zero W]

/-- Proof of 28.4: the integers `⟨y, e_i⟩` are short, as `lg M ≤ 2 β₁ + 3` and `|⟨y - c, e_i⟩| ≤ M/2` on `𝒬`. -/
private theorem Wide.Valid.outcome_le (h : q.Valid) {V : _ → Matrix W W ℂ} {out}
    (unitary : Ket.IsUnitary (q.step.op V out)) {y}
    (hy : y ∈ ((Ket.born (q.step.op V out *ᵥ Ket.ket 0)).map fun r => r.1.2.val).support) (i) :
    |y i| ≤ 2 ^ (3 * q.bits + 6) := by
  obtain ⟨x, occurs, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  have unit := (Crypto.Quantum.nsq_mulVec_of_isometry _ unitary _).trans (Ket.nsq_ket (0 : q.step.Regs × W))
  have amplitude : (q.step.op V out *ᵥ Ket.ket 0) x ≠ 0 := fun zero =>
    occurs (by rw [Ket.born, dite_eq_left unit, PMF.ofFintype_apply, zero]; simp)
  have window := h.step.toInput.mem_window_of_ne amplitude i
  have log_le : q.step.log ≤ 2 * q.bits + 3 := logMod_le _
  have center : |(q.c i : ℝ)| ≤ 2 ^ q.bits := by
    have bits : leafCount (q.sSq • q.H) + (leafCount q.c + leafCount q.ε) ≤ q.bits := h.bits
    exact_mod_cast rat_abs_le_of_leafCount ((leafCount_apply_le q.c i).trans (by omega))
  have inside : |(x.1.2.val i : ℝ) - q.c i| ≤ 2 ^ q.step.log / 2 := by
    push_cast at window
    exact abs_le.2 ⟨window.1.le, window.2⟩
  have bound : |(x.1.2.val i : ℝ)| ≤ 2 ^ (3 * q.bits + 6) :=
    calc |(x.1.2.val i : ℝ)| = |(x.1.2.val i : ℝ) - q.c i + q.c i| := by rw [sub_add_cancel]
      _ ≤ 2 ^ q.step.log / 2 + 2 ^ q.bits := (abs_add_le ..).trans (add_le_add inside center)
      _ ≤ 2 ^ (3 * q.bits + 5) + 2 ^ (3 * q.bits + 5) := by
          gcongr
          exacts [(half_le_self (by positivity)).trans (pow_le_pow_right₀ one_le_two (by omega)), one_le_two, by omega]
      _ = _ := by ring
  exact_mod_cast bound

/-- Proof of 28.4: by Lemma 7.1 (b) we may assume that `s = 1`. -/
private theorem Wide.Valid.law_eq (h : q.Valid) :
    gaussianLaw (fun y : Fin q.m → ℤ => (quad q.H⁻¹ (fun i => y i - q.c i) / q.sSq : ℚ)) = q.step.law := by
  have width : (0 : ℝ) < q.sSq := mod_cast h.width_pos
  have scaled : q.step.gramR = √q.sSq ^ 2 • matR q.H := by ext; simp [width.le]
  rw [Step.law, scaled, Sampler.dualLaw_smul (Matrix.posDef_map_ratCast_iff.2 h.posDef) (Real.sqrt_pos.2 width),
    Real.sq_sqrt width.le]
  refine congrArg gaussianLaw (funext fun y => ?_)
  rw [Rat.cast_div, inv_map_ringHom, ← eq_ratCast (Rat.castHom ℝ), ← quad_map]
  exact congrArg (quad _ · / _) (funext fun i => by simp)

open Staged in
/-- A unitary circuit on fresh qubits, measured. -/
theorem hasLaw_born {T Y : Type} [Fintype T] [DecidableEq T] [Zero T] {U : Staged T T}
    (unitary : Ket.IsUnitary U.mat) (out : T → Y) :
    (Trial.born (Staged.map (fun _ => 0) ⨾ U) out).HasLaw ((Ket.born (U.mat *ᵥ Ket.ket 0)).map out) := by
  have column : ((Staged.map (fun _ : Unit => 0) ⨾ U).mat · ()) = U.mat *ᵥ Ket.ket 0 := by
    ext
    rw [Staged.mat_map_seq]
    simp
  rw [← column]
  exact .born (column ▸ (Crypto.Quantum.nsq_mulVec_of_isometry _ unitary _).trans (Ket.nsq_ket _)) _

end

/-- Proposition 28.4, for every unitary form of `𝒞`. -/
theorem samples_staged : WideStaged := by
  intro q μ draw room finds W _ _ _ V out unitary chooses
  have h : q.Valid := ⟨draw, room⟩
  have coherent : q.step.Coherent (q.kernel μ) (fun t => (V t).mat) out :=
    ⟨Ket.nsq_ket _, unitary, fun t => (chooses t).unique (hasLaw_born (unitary t) _)⟩
  have near := h.step.toInput.samples (h.rare finds) coherent
  have measured := hasLaw_born (q.step.mat_circuit V out ▸ near.unitary) (·.1.2.val)
  rw [q.step.mat_circuit] at measured
  dsimp only
  rw [h.law_eq]
  exact ⟨q.step.stateNear (q.step.mat_regev V out ▸ near.state), _, measured, near.law,
    fun _ => h.outcome_le near.unitary⟩

/-- Proposition 28.4 in the words of Proposition B.2. -/
theorem Wide.Valid.samples {q : Wide} {μ : q.Lister} (h : q.Valid) (finds : q.Finds μ) :
    q.step.Samples (q.kernel μ) := fun W _ _ _ V out coherent => by
  have unitary := h.step.toInput.op_unitary (out := out) coherent.unitary
  obtain ⟨state, ν, measured, near, -⟩ := samples_staged q μ h.toIsWideDraw h.room finds W (fun t => .step (V t)) out
    coherent.unitary fun t =>
      Eq.mp (congrArg _ (coherent.law t).symm) (hasLaw_born (U := .step (V t)) (coherent.unitary t) _)
  have operator : (q.step.circuit (fun t => .step (V t)) out).mat = q.step.op V out := q.step.mat_circuit ..
  rw [h.law_eq] at state near
  obtain rfl := measured.unique (hasLaw_born (operator ▸ unitary) _)
  refine ⟨unitary, ?_, operator ▸ near⟩
  have column : ((q.step.circuit (fun t => .step (V t)) out).mat · 0) = q.step.op V out *ᵥ Ket.ket 0 := by
    ext
    simp [operator]
  refine (column ▸ state).gap_le (emb := q.step.final) (fun _ _ e => ?_) (fun _ => rfl)
    fun p zero => ⟨p.1.2, ?_⟩
  · exact congrArg (·.1.2) e
  · exact Prod.ext (Prod.ext (congrArg Prod.fst zero).symm rfl) (congrArg Prod.snd zero).symm

/-- A family of uniform circuits `𝒞₀`, with `𝒞` as in Construction 28.3, for data to which Proposition 28.4 applies
(`near`, by `Wide.Valid.samples`). -/
theorem samples_wide [Extra] [Extra.Had] {Q : QCtx} {F : Family Q} (h : F.Polys) (hQ : Q.Fine) {N W : Q.par.ι → ℕ}
    (hN : Poly Q.par N) (space : ∀ i, W i ≤ N i) {X : Q.all.ι → Type} [∀ j, Enc (X j)] {x : ∀ j, X j}
    (hx : Poly Q.all x) {H : ∀ j, Matrix (Fin (F.step j).m) (Fin (F.step j).m) ℚ} (read : PartOf H x)
    {G : ∀ j, Matrix (Fin (F.step j).m) (Fin (F.step j).m) ℤ}
    {ϱ : Q.all.ι → ℚ} {C₀ : ∀ j, (Fin (F.step j).m → ℚ) → Trial (List (Fin (F.step j).m → ℚ))}
    (valid : ∀ j, (F.step j).Valid) (near : ∀ j (μ : Words _ _ → PMF _), (∀ t, 1 - ((F.step j).ε : ℝ) ^ 2 / 2 ^ 8 ≤
      (μ t).prob {l | ∀ z, z ∈ l ↔ z ∈ errors (G j) (ϱ j) ((F.step j).target t)}) →
      (F.step j).Samples fun t => ((μ t).map (nearest (H j))).map (Option.map (F.step j).scale))
    (uniform : ∀ {P}, let Q' := (Q.ext X P).reg fun p => Words (F.step p.1).m (F.step p.1).log
      Q'.Fine → Poly Q'.all (fun p => x p.1.1) → Poly Q'.all (fun p => (F.step p.1.1).target p.2.1) →
      CTrial Q' N W (fun p => C₀ p.1.1 ((F.step p.1.1).target p.2.1)) ∧
        ∀ p : Q'.all.ι, Listing (C₀ p.1.1 ((F.step p.1.1).target p.2.1))
          (errors (G p.1.1) (ϱ p.1.1) ((F.step p.1.1).target p.2.1)) ((F.step p.1.1).ε ^ 2 / 2 ^ 8 : ℚ)) :
    F.Samples N (fun j => (F.step j).onCosets fun t => nearestTrial (H j) (C₀ j t)) x := by
  refine h.samples hQ valid hN hx space (good := fun j t ν => ∃ μ, μ.map (nearest (H j)) = ν ∧
    Lists μ (errors (G j) (ϱ j) ((F.step j).target t)) ((F.step j).ε ^ 2 / 2 ^ 8 : ℚ))
    (fun cosets known target => ?_) fun j ν good => ?_
  · obtain ⟨circuit, laws⟩ := uniform cosets known target
    exact ⟨circuit.compute ((read known).weaken.nearest .var), fun p => have ⟨μ, law, lists⟩ := laws p
      ⟨_, hasLaw_nearestTrial _ law, μ, rfl, lists⟩⟩
  · choose μ same lists using good
    exact funext same ▸ near j μ fun t => le_of_eq_of_le (by push_cast; rfl) (lists t).all

end QL.Ball
