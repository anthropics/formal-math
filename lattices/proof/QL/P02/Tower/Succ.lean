/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P02.Tower.Periods
public import QL.P02.Tower.Inv
import QL.P02.Sis.Trial
public import QL.LinAlg.Euclid.Norm

/-! # Paper 2, Lemma 11.9, (Success probability): uniformity of the queries, success of an attempt -/

public section

namespace QL.P02.Tw

open Matrix Common
open PMF (uniformOnSet mem_of_mem_support_uniformOnSet)
open scoped ENNReal

variable {n m q : ℕ} (T : Tw n m q)

/-- The inputs that vanish outside `S` and are annihilated by `q^(E_j)` at the indices of level `j`. The cosets of
`fiber j {l | j ≤ level l}` are the inputs with the same generators of `ℱ_j`. -/
@[expose] noncomputable def fiber (j : ℕ) (S : Set (Fin T.mb)) : AddSubgroup (Input n T.modulus) where
  carrier := {e | ∀ l : Fin T.mb, (l ∉ S → e l = 0) ∧ (T.level l = j → q ^ T.E j • e l = 0)}
  add_mem' {a b} h h' l := ⟨fun e => by simp [(h l).1 e, (h' l).1 e], fun e => by simp [(h l).2 e, (h' l).2 e]⟩
  zero_mem' l := by simp
  neg_mem' {a} h l := ⟨fun e => by simp [(h l).1 e], fun e => by simp [(h l).2 e]⟩

/-- The leading indices of the vectors of the batch number `β`. -/
@[expose] def leads (P : List T.Led) (β : ℕ) : Set (Fin T.mb) :=
  {l | ∃ i, ∃ h : i < P.length, β * T.a * m ≤ i ∧ i < (β + 1) * T.a * m ∧ P[i].1 = l}

/-- The changes of the input that the iterations before the present one do not see. -/
@[expose] noncomputable def shifts (j : ℕ) (l : Fin T.mb) (lead : Fin m → Fin T.mb) : AddSubgroup (Input n T.modulus) :=
  T.fiber j (insert l (Set.range lead)) ⊓
    (nsmulAddMonoidHom (q ^ (T.E (j + 1) + 1))).ker.comap (Pi.evalAddMonoidHom _ l)

/-- The tuple `y` with the leading indices `lead` has not been used for `v = w - w_l^(0)`. -/
structure Unused (j : ℕ) (l : Fin T.mb) (lead : Fin m → Fin T.mb) (y : Fin m → T.ZV) (v : T.ZV) : Prop where
  valid : T.Valid
  le : j ≤ T.js
  level : T.level l = j + 1
  inj : lead.Injective
  member : ∀ t, T.Member j (lead t, y t)
  zero : ∀ l' ∈ insert l (Set.range lead), v l' = 0

/-- The syndrome `𝐚(q^(d-τ) w)` of an iteration of stage `τ`, for `w = w_l^(0) + v` and `l` of level `j`. -/
@[expose] noncomputable def syndrome (a : Input n T.modulus) (j : ℕ) (l : Fin T.mb) (τ : ℕ) (v : T.ZV) :
    Fin n → ZMod q := a.read q ((q : ℤ) ^ (T.d - τ) • (T.start j l + v))

/-- The query that is formed from the syndrome `σ` and the elements `ρ_t = 𝐚(y_t)`. -/
@[expose] noncomputable def form (τ : ℕ) (ς : Fin m → Bool) (x : Fin m × (Fin m → ZMod q)) :
    (Fin n → ZMod q) × (Fin m → Fin n → ZMod q) →+ Matrix (Fin n) (Fin m) (ZMod q) :=
  .mk' (fun u => of fun i t => T.coef τ ς x.1 t * u.2 t i + x.2 t * u.1 i) fun _ _ => by
    ext
    simp [mul_add, add_add_add_comm]

/-- The bound for `∑_t b_(τ,t)²`. -/
@[expose] noncomputable def coefBd (τ : ℕ) : ℝ := if τ = T.d then (T.bsq - 1 : ℝ) else T.bsq / (q ^ (T.d - τ)) ^ 2

/-- The bound for `∑_(τ ≤ i) ∑_t b_(τ,t)²`. -/
@[expose] noncomputable def coefSum (i : ℕ) : ℝ := ∑ τ ∈ Finset.range i, T.coefBd (τ + 1)

/-- An iteration with a uniform query. -/
@[expose] noncomputable def idealIter [NeZero m] [NeZero q] (𝒪 : SisOrc n m q) (τ : ℕ) (y : Fin m → T.ZV) (s : T.Att) :
    PMF T.Att :=
  (uniformLaw (Fin m → Bool)).bind fun ς => (goodLaw 𝒪).map fun z =>
    T.next τ y s ⟨ς, z.1, T.syms τ y s.2.1 ς z.1, z.2.1, z.2.2⟩

/-- The iterations for the first `k` tuples, with uniform queries. -/
@[expose] noncomputable def idealBatch [NeZero m] [NeZero q] (𝒪 : SisOrc n m q) (P : List T.Led) (β k : ℕ) :
    PMF T.Att :=
  (List.range k).foldl (fun μ i => μ.bind fun s =>
    if s.1 + 1 = T.stage i then T.idealIter 𝒪 (T.stage i) (T.tuple P β i) s else .pure s) (.pure (0, 0, []))

variable {T} {𝒪 : SisOrc n m q} {P : List T.Led} {j β : ℕ} {l : Fin T.mb} {a : Input n T.modulus}

/-! ## Uniformity of the queries -/

theorem fibre_mono {S S' : Set (Fin T.mb)} (h : S ⊆ S') : T.fiber j S ≤ T.fiber j S' :=
  fun _ he l => ⟨fun c => (he l).1 fun c' => c (h c'), (he l).2⟩

theorem Shape.level_of_mem_leads (hP : T.Shape j P) : ∀ i ∈ T.leads P β, T.level i = j := by
  rintro _ ⟨i, h, -, -, rfl⟩
  exact (hP.member _ (List.getElem_mem h)).level

theorem mem_shifts {lead e} :
    e ∈ T.shifts j l lead ↔ e ∈ T.fiber j (insert l (Set.range lead)) ∧ q ^ (T.E (j + 1) + 1) • e l = 0 := Iff.rfl

private theorem Batch.dvd (hT : T.Valid) {E k s} (h : T.Batch E P β k s) (hk : k < T.a) :
    ∀ c ∈ T.readsAtt s, (q : ℤ) ∣ c.1 := by
  have read {k} {s : T.Att} {ς x} (hk : k + 1 < T.a) (ih : ∀ c ∈ T.readsAtt s, (q : ℤ) ∣ c.1) :
      ∀ c ∈ Set.range (T.syms (T.stage k) (T.tuple P β k) s.2.1 ς x) ∪ T.readsAtt s, (q : ℤ) ∣ c.1 := by
    rintro _ (⟨t, rfl⟩ | hc)
    · exact (dvd_pow_self _ (by grind [hT.stage_mem (Nat.lt_of_succ_lt hk)])).mul_left _
    · exact ih _ hc
  induction h using Batch.induct with
  | zero => simp [readsAtt]
  | idle k s _ _ ih => exact ih (by omega)
  | miss k s _ ς x A o _ _ ih => exact readsAtt_cons .. ▸ read hk (ih (by omega))
  | hit k s _ ς x z o _ _ _ ih => exact readsAtt_cons .. ▸ read hk (ih (by omega))

/-- The leading indices of the tuple number `k`; the earlier iterations have not used it. -/
private theorem Ready.exists_lead (hP : T.Ready j P) (hl : T.level l = j + 1) (hβ : β < T.μ) {k} (hk : k < T.a) :
    ∃ lead : Fin m → Fin T.mb, Set.range lead ⊆ T.leads P β ∧ ∀ E s, T.Batch E P β k s →
      T.Unused j l lead (T.tuple P β k) s.2.1 ∧ ∀ c ∈ T.readsAtt s, ∀ l' ∈ insert l (Set.range lead), c.2 l' = 0 := by
  choose lt eq using hP.tuple_eq hβ hk
  let lead (t : Fin m) := (P[(β * T.a + k) * m + t]'(lt t)).1
  refine ⟨lead, ?_, fun E s h => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, lt t, (position_mem hk t).1, (position_mem hk t).2, rfl⟩
  have level {i} (h : i < P.length) : T.level P[i].1 = j := (hP.member _ (List.getElem_mem h)).level
  have earlier (i) (hi : i < k) (t) : ∀ l' ∈ insert l (Set.range lead), T.tuple P β i t l' = 0 := by
    obtain ⟨h, e⟩ := hP.tuple_eq hβ (hi.trans hk) t
    have position (t' : Fin m) : (β * T.a + i) * m + t < (β * T.a + k) * m + t' :=
      calc _ < (β * T.a + i) * m + m := Nat.add_lt_add_left t.2 _
        _ = (β * T.a + (i + 1)) * m := by ring
        _ ≤ (β * T.a + k) * m + t' := le_add_right (by gcongr; exact hi)
    rw [e]
    rintro _ (rfl | ⟨t', rfl⟩)
    · exact (hP.member _ (List.getElem_mem h)).vanish _ (by grind [level h]) (by omega)
    · exact (hP.member _ (List.getElem_mem h)).vanish _ (fun e => (position t').ne' (hP.eq_of_lead_eq _ _ e))
        (level _).ge
  obtain ⟨zero, reads⟩ := h.mem (Z := T.vanish (insert l (Set.range lead))) fun i hi t =>
    ⟨earlier i hi t, fun l' hl' => by simp [shrink, earlier i hi t l' hl']⟩
  refine ⟨?_, reads⟩
  exact {
    valid := hP.valid, le := hP.le, level := hl, zero
    inj := fun t t' e => Fin.ext (by simpa using hP.eq_of_lead_eq _ _ e)
    member := fun t => eq t ▸ hP.member _ (List.getElem_mem _) }

section
variable [NeZero q]

private theorem exists_root {N D r : ℕ} [NeZero N] (hN : N = q ^ D) (le : r + 1 ≤ D) (y : ZMod q) :
    ∃ x : ZMod N, q ^ r • toTor N x = toTor q y := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective y
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le le
  refine ⟨(k * q ^ c : ℤ), ?_⟩
  rw [toTor_intCast, toTor_intCast, ← AddCircle.coe_nsmul, hN]
  congr 1
  simp [pow_add]
  field_simp [NeZero.ne (q : ℚ)]

theorem tor_eq_zero_of_vanish {e : Input n T.modulus} {c : T.ZV} (h : ∀ l, e l ≠ 0 → c l = 0) : e.tor c = 0 := by
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases zero : e l = 0
  · ext
    simp [Input.el, zero]
  · simp [h l zero]

theorem smul_el_eq_zero {e : Input n T.modulus} {l} {k : ℕ} : k • e.el l = 0 ↔ k • e l = 0 := by
  simp only [funext_iff, Pi.smul_apply, Input.el, ← map_nsmul, Pi.zero_apply, map_eq_zero_iff _ toTor_injective]

theorem tor_eq_zero_of_mem_fibre {S e} (he : e ∈ T.fiber j S) {c : T.ZV} (h : ∀ l ∈ S, c l = 0) : e.tor c = 0 :=
  tor_eq_zero_of_vanish fun l ne => h l (by_contra fun notMem => ne ((he l).1 notMem))

/-- `q 𝐚(y) = 0` holds on the whole coset. -/
theorem Ready.ann_add (hP : T.Ready j P) (ann : ∀ y ∈ P, q • a.tor y.2 = 0) {S : Set (Fin T.mb)}
    (hS : ∀ l ∈ S, j ≤ T.level l) {e} (he : e ∈ T.fiber j S) : ∀ y ∈ P, q • (a + e).tor y.2 = 0 := fun y hy => by
  rw [a.add_tor, smul_add, ann y hy, zero_add, Input.tor, Finset.smul_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  obtain rfl | ne := eq_or_ne l y.1
  · rw [(hP.member y hy).lead, ← Nat.cast_pow, natCast_zsmul, smul_smul, ← hP.valid.pow_E hP.le, smul_el_eq_zero]
    exact (he _).2 (hP.member y hy).level
  · by_cases mem : l ∈ S
    · simp [(hP.member y hy).vanish l ne (hS l mem)]
    · ext
      simp [Input.el, (he l).1 mem]

private theorem read_add {e : Input n T.modulus} {c : T.ZV} (h : q • a.tor c = 0) (h' : q • e.tor c = 0) :
    (a + e).read q c = a.read q c + e.read q c := by
  ext i
  simpa [Input.read_eq, Input.add_tor] using ofTor_add (congrFun h i) (congrFun h' i)

private theorem ofTor_zsmul {u : Tor} (hu : q • u = 0) (k : ℤ) : ofTor q (k • u) = k • ofTor q u := by
  obtain ⟨u, rfl⟩ := exists_toTor_eq.2 hu
  rw [← map_zsmul, ofTor_toTor, ofTor_toTor]

private theorem read_smul {c : T.ZV} (h : q • a.tor c = 0) {k : ℕ} :
    a.read q ((q : ℤ) ^ k • c) = q ^ k • a.read q c := by
  ext i
  rw [Input.read_eq, Input.read_eq, a.tor_smul]
  simpa using ofTor_zsmul (congrFun h i) (q ^ k)

/-- The query consists of the elements `ψ_t ς_t 𝐚(y_t) + φ_t 𝐚(q^(d-τ) w)`. -/
private theorem inst_eq_form {τ y v} (ann : ∀ t, q • a.tor (y t) = 0)
    (syn : q • q ^ (T.d - τ) • a.tor (T.start j l + v) = 0) (ς x) :
    T.inst (a.read q ∘ T.lift j l) (T.syms τ y v ς x) =
      T.form τ ς x (T.syndrome a j l τ v, fun t => a.read q (y t)) := by
  ext i t
  have old : q • a.tor (y t) i = 0 := congrFun (ann t) i
  have new : q • q ^ (T.d - τ) • a.tor (T.start j l + v) i = 0 := congrFun syn i
  simp only [inst, form, syndrome, Input.read_eq, Function.comp, tor_lift_syms, of_apply, AddMonoidHom.mk'_apply]
  rw [a.tor_smul, ← Nat.cast_pow, natCast_zsmul _ (q ^ _), Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    ofTor_add (by rw [smul_comm, old, smul_zero]) (by rw [smul_comm, new, smul_zero]), ofTor_zsmul old,
    ofTor_zsmul new]
  simp

private theorem coef_mul_self {q : ℕ} {T : Tw n m q} {τ ς} {i₀ t : Fin m} (kept : ¬(τ = T.d ∧ t = i₀)) :
    (T.coef τ ς i₀ t : ZMod q) * T.coef τ ς i₀ t = 1 := by
  rw [coef, ite_eq_right kept]
  split_ifs <;> simp

/-- Before the last stage, uniform elements `𝐚(y_t)` give a uniform query, whatever the syndrome. -/
private theorem map_form_early {τ} (early : τ ≠ T.d) (ς x) (σ : Fin n → ZMod q) :
    ((uniformLaw _).map fun ρ => T.form τ ς x (σ, ρ)) = uniformLaw _ := by
  have surj : Function.Surjective ((T.form τ ς x).comp (.inr _ _)) := fun M =>
    ⟨fun t i => T.coef τ ς x.1 t * M i t, by
      ext i t
      simp [form, ← mul_assoc, coef_mul_self fun last => early last.1]⟩
  rw [← PMF.map_add_left_uniform (T.form τ ς x (σ, 0)), ← PMF.map_uniform_of_surjective _ surj,
    PMF.map_comp]
  same_draws with ρ
  simp [← map_add]

/-- In the last stage, the uniform syndrome makes up for the omitted vector. -/
private theorem map_form_last {τ} (last : τ = T.d) (ς) {x : Fin m × (Fin m → ZMod q)} (hx : IsUnit (x.2 x.1)) :
    (uniformLaw _).map (T.form τ ς x) = uniformLaw _ := by
  refine PMF.map_uniform_of_surjective _ fun M => ?_
  let σ : Fin n → ZMod q := fun i => (hx.unit⁻¹ : (ZMod q)ˣ) * M i x.1
  refine ⟨(σ, fun t i => T.coef τ ς x.1 t * (M i t - x.2 t * σ i)), Matrix.ext fun i t => ?_⟩
  obtain rfl | kept := eq_or_ne t x.1
  · simp [form, σ, coef, last, ← mul_assoc]
  · simp [form, ← mul_assoc, coef_mul_self fun omitted => kept omitted.2]

/-- The element `q^(E_j - 1) 𝐚_l`, for `l` of level `j ≤ j_*`, can be any element of `𝕋_q^n`. -/
private theorem exists_lead_root (hT : T.Valid) (hj : j ≤ T.js) (hl : T.level l = j) (ρ : Fin n → ZMod q) :
    ∃ z : Fin n → ZMod (T.modulus l), ∀ i, q ^ (T.E j - 1) • toTor _ (z i) = toTor q (ρ i) := by
  have pos := hT.E_pos hj
  obtain ⟨D, hD, le⟩ : ∃ D, T.modulus l = q ^ D ∧ T.E j ≤ D := by
    rw [modulus, hl]
    split_ifs with zero
    exacts [⟨_, rfl, by rw [zero]⟩, ⟨_, rfl, by omega⟩]
  choose z hz using fun i => exists_root hD (r := T.E j - 1) (by omega) (ρ i)
  exact ⟨z, hz⟩

/-- The change of `𝐚(y)` is that of `q^(E_j - 1) 𝐚_l`, for the leading index `l` of `y`. -/
private theorem Member.tor_eq {y : T.ZV} (hy : T.Member j (l, y)) {S e} (he : e ∈ T.fiber j S)
    (level : ∀ l' ∈ S, j ≤ T.level l') : e.tor y = q ^ (T.E j - 1) • e.el l := by
  have rest : ∀ l' ∈ S, (y - Pi.single l ((q : ℤ) ^ (T.E j - 1)) : T.ZV) l' = 0 := fun l' hl' => by
    obtain rfl | ne := eq_or_ne l' l
    · simpa [sub_eq_zero] using hy.lead
    · simpa [ne] using hy.vanish l' ne (level l' hl')
  rw [← sub_add_cancel y (Pi.single l (q ^ (T.E j - 1))), e.tor_add, tor_eq_zero_of_mem_fibre he rest, zero_add,
    e.tor_single, ← Nat.cast_pow, natCast_zsmul]

namespace Unused

variable {lead : Fin m → Fin T.mb} {y : Fin m → T.ZV} {v : T.ZV} (h : T.Unused j l lead y v)
include h

/-- The change of `𝐚(y_t)`. -/
private theorem tor_tuple {e} (he : e ∈ T.shifts j l lead) (t) : e.tor (y t) = q ^ (T.E j - 1) • e.el (lead t) := by
  refine (h.member t).tor_eq he.1 ?_
  rintro _ (rfl | ⟨t, rfl⟩)
  exacts [h.level ▸ j.le_succ, (h.member t).level.ge]

/-- The change of `𝐚(w)`. -/
private theorem tor_vector {e} (he : e ∈ T.shifts j l lead) :
    e.tor (T.start (j + 1) l + v) = q ^ T.E (j + 1) • e.el l := by
  rw [e.tor_add, tor_eq_zero_of_mem_fibre he.1 h.zero, add_zero, start, e.tor_single, ← Nat.cast_pow, natCast_zsmul]

private theorem smul_tor_tuple {e} (he : e ∈ T.shifts j l lead) (t) : q • e.tor (y t) = 0 := by
  rw [h.tor_tuple he, smul_smul, ← h.valid.pow_E h.le, smul_el_eq_zero, (he.1 _).2 (h.member t).level]

private theorem smul_tor_vector {e} (he : e ∈ T.shifts j l lead) : q • e.tor (T.start (j + 1) l + v) = 0 := by
  rw [h.tor_vector he, smul_smul, ← pow_succ', smul_el_eq_zero, (mem_shifts.1 he).2]

/-- For a shift `e`, the elements `q^(E_(j+1)) e_l` and `q^(E_j - 1) e_(lead t)` of `𝕋_q^n` can be prescribed. -/
private theorem exists_shift (σ : Fin n → ZMod q) (ρ : Fin m → Fin n → ZMod q) : ∃ e ∈ T.shifts j l lead,
    (∀ i, q ^ T.E (j + 1) • e.el l i = toTor q (σ i)) ∧ ∀ t i, q ^ (T.E j - 1) • e.el (lead t) i = toTor q (ρ t i) := by
  have pos := h.valid.E_pos h.le
  have two_le : 2 ≤ T.d := h.valid.two_le_d
  have ne (t) : lead t ≠ l := by grind [(h.member t).level, h.level]
  have entry (l' : Fin T.mb) : ∃ z : Fin n → ZMod (T.modulus l'),
      (l' = l → ∀ i, q ^ T.E (j + 1) • toTor _ (z i) = toTor q (σ i)) ∧
      (∀ t, l' = lead t → ∀ i, q ^ (T.E j - 1) • toTor _ (z i) = toTor q (ρ t i)) ∧
      (l' ∉ insert l (Set.range lead) → z = 0) := by
    by_cases mem : l' ∈ insert l (Set.range lead)
    · rcases mem with rfl | ⟨t, rfl⟩
      · choose z hz using fun i => exists_root (r := T.E (j + 1)) (modulus_of_level h.level) (by omega) (σ i)
        exact ⟨z, fun _ => hz, fun t e => (ne t e.symm).elim, by simp⟩
      · obtain ⟨z, hz⟩ := exists_lead_root h.valid h.le (h.member t).level (ρ t)
        exact ⟨z, fun e => (ne t e).elim, fun t' e => h.inj e ▸ hz, by simp⟩
    · exact ⟨0, fun e => (mem (.inl e)).elim, fun t e => (mem (.inr ⟨t, e.symm⟩)).elim, fun _ => rfl⟩
  choose e new old zero using entry
  have kill {r : ℕ} {l'} {w : Fin n → ZMod q} (h : ∀ i, q ^ r • toTor _ (e l' i) = toTor q (w i)) :
      q ^ (r + 1) • e l' = 0 := by
    refine smul_el_eq_zero.1 (funext fun i => ?_)
    rw [pow_succ', mul_smul, Pi.smul_apply, Pi.smul_apply, Input.el, h]
    exact exists_toTor_eq.1 ⟨_, rfl⟩
  refine ⟨e, mem_shifts.2 ⟨fun l' => ⟨zero l', fun level => ?_⟩, kill (new l rfl)⟩, new l rfl, fun t => old _ t rfl⟩
  by_cases mem : l' ∈ insert l (Set.range lead)
  · rcases mem with rfl | ⟨t, rfl⟩
    · grind [h.level]
    · simpa [Nat.sub_add_cancel pos] using kill (old _ t rfl)
  · simp [zero l' mem]

/-- The changes of `𝐚(w)` and of the `𝐚(y_t)` are independent and uniform in `𝕋_q^n`, as they depend on
different indices. -/
private theorem map_change : ((uniformOnSet (T.shifts j l lead)).map fun e =>
    (e.read q (T.start (j + 1) l + v), fun t => e.read q (y t))) = uniformLaw _ := by
  classical
  let φ : T.shifts j l lead →+ (Fin n → ZMod q) × (Fin m → Fin n → ZMod q) :=
    .mk' (fun e => (e.1.read q (T.start (j + 1) l + v), fun t => e.1.read q (y t))) fun e e' =>
      Prod.ext (read_add (h.smul_tor_vector e.2) (h.smul_tor_vector e'.2))
        (funext fun t => read_add (h.smul_tor_tuple e.2 t) (h.smul_tor_tuple e'.2 t))
  have surj : Function.Surjective φ := fun ⟨σ, ρ⟩ => by
    obtain ⟨e, he, new, old⟩ := h.exists_shift σ ρ
    refine ⟨⟨e, he⟩, Prod.ext (funext fun i => ?_) (funext₂ fun t i => ?_)⟩
    · simp [φ, Input.read_eq, h.tor_vector he, new, ofTor_toTor]
    · simp [φ, Input.read_eq, h.tor_tuple he, old, ofTor_toTor]
  same_draws [PMF.uniformOnSet_eq_map, ← PMF.map_uniform_of_surjective φ surj]

variable {τ : ℕ} (ann : ∀ t, q • a.tor (y t) = 0) (syn : q • q ^ (T.d - τ) • a.tor (T.start (j + 1) l + v) = 0)
include ann syn

/-- P02, proof of Lemma 11.9. Given the earlier iterations (`given_earlier`) and the syndrome, the elements `𝐚(y_t)` are
independent and uniform; the syndrome is determined in a stage `τ < d`, and uniform in stage `d`. -/
theorem map_reads : ((uniformOnSet (T.shifts j l lead)).map fun e =>
      (T.syndrome (a + e) (j + 1) l τ v, fun t => (a + e).read q (y t))) =
    (if τ < T.d then .pure (T.syndrome a (j + 1) l τ v) else uniformLaw _).bind fun σ => (uniformLaw _).map (σ, ·) := by
  have shifted (e) (he : e ∈ (uniformOnSet (T.shifts j l lead)).support) :
      (T.syndrome (a + e) (j + 1) l τ v, fun t => (a + e).read q (y t)) =
        (T.syndrome a (j + 1) l τ v + q ^ (T.d - τ) • e.read q (T.start (j + 1) l + v),
          (fun t => a.read q (y t)) + fun t => e.read q (y t)) := by
    have vector := h.smul_tor_vector (mem_of_mem_support_uniformOnSet he)
    refine Prod.ext ?_ (funext fun t => read_add (ann t) (h.smul_tor_tuple (mem_of_mem_support_uniformOnSet he) t))
    rw [← read_smul vector]
    refine read_add ?_ ?_
    all_goals rw [Input.tor_smul, ← Nat.cast_pow, natCast_zsmul]
    exacts [syn, by rw [smul_comm, vector, smul_zero]]
  have tuple (σ : Fin n → ZMod q) :
      (uniformLaw _).map (fun ρ => (σ, (fun t => a.read q (y t)) + ρ)) =
        (uniformLaw (Fin m → Fin n → ZMod q)).map (σ, ·) := by
    conv_rhs => rw [← PMF.map_add_left_uniform fun t => a.read q (y t), PMF.map_comp]
    rfl
  have pushed := congrArg (PMF.map fun u => (T.syndrome a (j + 1) l τ v + q ^ (T.d - τ) • u.1,
    (fun t => a.read q (y t)) + u.2)) h.map_change
  rw [PMF.map_comp, PMF.uniform_prod] at pushed
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, tuple] at pushed
  rw [PMF.map_congr_support shifted, pushed]
  split_ifs with early
  · have killed (σ : Fin n → ZMod q) : q ^ (T.d - τ) • σ = 0 := by
      ext
      simp [show T.d - τ ≠ 0 by omega]
    simp [killed]
  · conv_rhs => rw [← PMF.map_add_left_uniform (T.syndrome a (j + 1) l τ v), PMF.bind_map]
    simp [show T.d - τ = 0 by omega, Function.comp_def]

/-- The syndrome and the query of an iteration. -/
private theorem map_syndrome_inst (ς x) : ((uniformOnSet (T.shifts j l lead)).map fun e =>
      (T.syndrome (a + e) (j + 1) l τ v, T.inst ((a + e).read q ∘ T.lift (j + 1) l) (T.syms τ y v ς x))) =
    (if τ < T.d then .pure (T.syndrome a (j + 1) l τ v) else uniformLaw _).bind fun σ =>
      (uniformLaw _).map fun ρ => (σ, T.form τ ς x (σ, ρ)) := by
  have pushed := congrArg (PMF.map fun u => (u.1, T.form τ ς x u)) (h.map_reads ann syn)
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at pushed
  refine (PMF.map_congr_support fun e he => congrArg _ (inst_eq_form (fun t => ?_) ?_ ς x)).trans pushed
  · rw [a.add_tor, smul_add, ann, h.smul_tor_tuple (mem_of_mem_support_uniformOnSet he), add_zero]
  · rw [a.add_tor, smul_add, smul_add, syn, smul_comm, h.smul_tor_vector (mem_of_mem_support_uniformOnSet he),
      smul_zero, add_zero]

end Unused

/-- PAPER. P02, after Algorithm 11.8. The input is uniform on a coset `𝐚 + shifts`, which the earlier iterations of the
attempt for `l` do not see: the tuple `y` of level `j`, with the leading indices `lead`, has not been used for
`w = w_l^(0) + v`. In a stage `τ < d` the query is uniform given the syndrome; in the last stage the syndrome is
uniform. -/
theorem uniform_query_syndrome {n m q : ℕ} [NeZero q] {T : Tw n m q} (hT : T.Valid) {j τ : ℕ} (hj : j ≤ T.js)
    {l : Fin T.mb} (hl : T.level l = j + 1) {lead : Fin m → Fin T.mb} (inj : lead.Injective) {y : Fin m → T.ZV}
    (member : ∀ t, T.level (lead t) = j ∧ (∀ i, (q : ℤ) ^ (T.E j - 1) ∣ y t i) ∧ y t (lead t) = q ^ (T.E j - 1) ∧
      (∀ i, i ≠ lead t → j ≤ T.level i → y t i = 0) ∧ T.normHat (y t) ≤ T.R j)
    {v : T.ZV} (unused : ∀ i ∈ insert l (Set.range lead), v i = 0) {a : Input n T.modulus}
    (tuple : ∀ t i, ∃ z : ℤ, a.eval ((q : ℤ) • y t) i = z)
    (vector : ∀ i, ∃ z : ℤ, a.eval ((q : ℤ) ^ (T.d - τ + 1) • (T.start (j + 1) l + v)) i = z) :
    let shifts : Set (Input n T.modulus) := {e | (∀ i, (i ∉ insert l (Set.range lead) → e i = 0) ∧
      (T.level i = j → q ^ T.E j • e i = 0)) ∧ q ^ (T.E (j + 1) + 1) • e l = 0}
    let w := T.start (j + 1) l + v
    let syndrome (a : Input n T.modulus) := a.read q ((q : ℤ) ^ (T.d - τ) • w)
    (τ < T.d → ∀ ς x, ((uniformOnSet shifts).map fun e => (syndrome (a + e), T.queryOf (a + e) τ w y ς x)) =
      (uniformLaw _).map (syndrome a, ·)) ∧
    (τ = T.d → ((uniformOnSet shifts).map fun e => syndrome (a + e)) = uniformLaw _) := by
  have h : T.Unused j l lead y v := ⟨hT, hj, hl, inj, fun t =>
    have ⟨level, dvd, first, vanish, norm⟩ := member t; ⟨level, dvd, first, vanish, norm⟩, unused⟩
  have ann (t) : q • a.tor (y t) = 0 := by rw [← natCast_zsmul, ← a.tor_smul, Input.tor_eq_zero.2 (tuple t)]
  have syn : q • q ^ (T.d - τ) • a.tor (T.start (j + 1) l + v) = 0 := by
    rw [smul_smul, ← pow_succ', ← natCast_zsmul, Nat.cast_pow, ← a.tor_smul, Input.tor_eq_zero.2 vector]
  refine ⟨fun early ς x => ?_, fun last => ?_⟩
  · have joint := h.map_syndrome_inst ann syn ς x
    simp only [inst_syms] at joint
    refine joint.trans ?_
    rw [ite_eq_left early, PMF.pure_bind, ← map_form_early early.ne ς x (T.syndrome a (j + 1) l τ v), PMF.map_comp]
    rfl
  · have pushed := congrArg (PMF.map Prod.fst) (h.map_reads ann syn)
    rwa [ite_eq_right last.not_lt, ← PMF.uniform_prod, PMF.map_fst_uniform, PMF.map_comp] at pushed

variable [NeZero m]

/-- The iterations before the tuple number `k` do not see a shift. -/
private theorem batchLaw_shift (hT : T.Valid) {k} (hk : k < T.a) {lead κ} (hκ : κ ∈ T.shifts j l lead)
    (unread : ∀ E s, T.Batch E P β k s → ∀ c ∈ T.readsAtt s, ∀ l' ∈ insert l (Set.range lead), c.2 l' = 0) :
    T.batchLaw 𝒪 ((a + κ).read q ∘ T.lift (j + 1) l) P β k = T.batchLaw 𝒪 (a.read q ∘ T.lift (j + 1) l) P β k := by
  refine local_batchLaw.eq fun s hs c hc => ?_
  have batch := batch_of_mem hs
  obtain ⟨r, hr⟩ := batch.dvd hT hk c hc
  have start : (q : ℤ) • κ.tor (T.start (j + 1) l) = 0 := by
    rw [start, κ.tor_single, ← Nat.cast_pow, natCast_zsmul, natCast_zsmul, smul_smul, ← pow_succ', smul_el_eq_zero,
      (mem_shifts.1 hκ).2]
  have zero : κ.tor (T.lift (j + 1) l c) = 0 := by
    rw [lift, κ.tor_add, tor_eq_zero_of_mem_fibre hκ.1 (unread _ s batch c hc), κ.tor_smul, hr, mul_comm, mul_smul,
      start, smul_zero, add_zero]
  simp only [Function.comp, Input.read_eq, a.add_tor, zero, add_zero]

omit [NeZero m] in
/-- P02, proof of Lemma 11.9: as `φ_i₀` is prime to `q`, the query of an iteration is uniform, given the earlier
iterations and the random choices, when the syndrome and the elements `𝐚(y_t)` have the law in `law_reads`. -/
private theorem bind_form {τ} (le : τ ≤ T.d) (ς) {x : Fin m × (Fin m → ZMod q)} (hx : IsUnit (x.2 x.1)) (σ₀) :
    ((if τ < T.d then .pure σ₀ else uniformLaw _ : PMF _).bind fun σ =>
      (uniformLaw _).map fun ρ => T.form τ ς x (σ, ρ)) =
      uniformLaw _ := by
  obtain last | early := le.eq_or_lt
  · rw [ite_eq_right last.not_lt, ← map_form_last last ς hx, PMF.uniform_prod]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  · simp only [map_form_early early.ne, PMF.bind_const]

private theorem idealBatch_succ (k) : T.idealBatch 𝒪 P β (k + 1) = (T.idealBatch 𝒪 P β k).bind fun s =>
    if s.1 + 1 = T.stage k then T.idealIter 𝒪 (T.stage k) (T.tuple P β k) s else .pure s := by
  simp only [idealBatch, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

variable (hP : T.Ready j P) (ann : ∀ y ∈ P, q • a.tor y.2 = 0) (hl : T.level l = j + 1) (hβ : β < T.μ) {k : ℕ}
include hP ann hl hβ

omit [NeZero m] in
/-- The elements of the next tuple and the next syndrome lie in `𝕋_q^n`. -/
private theorem torsion (hk : k < T.a) {e} (he : e ∈ T.fiber j (insert l (T.leads P β))) {s}
    (batch : T.Batch ((a + e).read q ∘ T.lift (j + 1) l) P β k s) : (∀ t, q • (a + e).tor (T.tuple P β k t) = 0) ∧
      q • q ^ (T.d - (s.1 + 1)) • (a + e).tor (T.start (j + 1) l + s.2.1) = 0 := by
  have level : ∀ l' ∈ insert l (T.leads P β), j ≤ T.level l' := by
    rintro _ (rfl | h)
    exacts [by omega, (hP.level_of_mem_leads _ h).ge]
  have ann' := hP.ann_add ann level he
  refine ⟨fun t => ?_, ?_⟩
  · obtain ⟨y, hy, e⟩ := hP.tuple hβ hk t
    exact e ▸ ann' y hy
  · obtain ⟨r, hr⟩ : q ^ (T.d - s.1) ∣ q * q ^ (T.d - (s.1 + 1)) := pow_succ' q _ ▸ pow_dvd_pow _ (by omega)
    rw [smul_smul, hr, mul_comm, mul_smul, batch.tor_eq_zero hl hk.le hP hβ ann', smul_zero]

/-- P02, proof of Lemma 11.9: conditioning on `ℱ_j`, the batch and the iterations before the tuple number `k`. These
iterations do not see the shifts, so what follows them may be averaged over the shifts; the tuple has not been used, and
its elements and the next syndrome lie in `𝕋_q^n`. -/
theorem given_earlier (hk : k < T.a) :
    ∃ lead : Fin m → Fin T.mb, ∀ {X : Type}
      (F : Input n T.modulus → T.Att → PMF X) (G : Input n T.modulus → T.Att → PMF X),
      (∀ b s, T.Unused j l lead (T.tuple P β k) s.2.1 → (∀ t, q • b.tor (T.tuple P β k t) = 0) →
      q • q ^ (T.d - (s.1 + 1)) • b.tor (T.start (j + 1) l + s.2.1) = 0 →
      ((uniformOnSet (T.shifts j l lead)).bind fun κ => F (b + κ) s) = G b s) →
      ((uniformOnSet (T.fiber j (insert l (T.leads P β)))).bind fun e =>
      (T.batchLaw 𝒪 ((a + e).read q ∘ T.lift (j + 1) l) P β k).bind (F (a + e))) =
      (uniformOnSet (T.fiber j (insert l (T.leads P β)))).bind fun e =>
      (T.batchLaw 𝒪 ((a + e).read q ∘ T.lift (j + 1) l) P β k).bind (G (a + e)) := by
  obtain ⟨lead, sub, unused⟩ := hP.exists_lead hl hβ hk
  refine ⟨lead, fun F G averaged => ?_⟩
  have le : T.shifts j l lead ≤ T.fiber j (insert l (T.leads P β)) :=
    inf_le_left.trans (fibre_mono (Set.insert_subset_insert sub))
  rw [uniformOnSet_bind le]
  refine PMF.bind_congr_support fun e he => ?_
  have before (κ) (hκ : κ ∈ (uniformOnSet (T.shifts j l lead)).support) := congrArg (PMF.bind · (F (a + e + κ)))
    (batchLaw_shift (𝒪 := 𝒪) (a := a + e) hP.valid hk (mem_of_mem_support_uniformOnSet hκ) fun E s h =>
      (unused E s h).2)
  simp only [← add_assoc]
  rw [PMF.bind_congr_support before, PMF.bind_comm]
  refine PMF.bind_congr_support fun s hs => ?_
  have batch := batch_of_mem hs
  obtain ⟨tuple, syn⟩ := torsion hP ann hl hβ hk (mem_of_mem_support_uniformOnSet he) batch
  exact averaged _ s (unused _ s batch).1 tuple syn

/-- P02, proof of Lemma 11.9, along the attempt: the joint law of the state `s` after the earlier iterations, the next
syndrome and the elements `𝐚(y_t)` of the next tuple, given `ℱ_j` and the batch. -/
theorem law_reads (hk : k < T.a) :
    ((uniformOnSet (T.fiber j (insert l (T.leads P β)))).bind fun e =>
      (T.batchLaw 𝒪 ((a + e).read q ∘ T.lift (j + 1) l) P β k).map fun s =>
        (s, T.syndrome (a + e) (j + 1) l (s.1 + 1) s.2.1, fun t => (a + e).read q (T.tuple P β k t))) =
      (uniformOnSet (T.fiber j (insert l (T.leads P β)))).bind fun e =>
      (T.batchLaw 𝒪 ((a + e).read q ∘ T.lift (j + 1) l) P β k).bind fun s =>
        (if s.1 + 1 < T.d then .pure (T.syndrome (a + e) (j + 1) l (s.1 + 1) s.2.1) else uniformLaw _).bind fun σ =>
          (uniformLaw _).map (s, σ, ·) := by
  obtain ⟨lead, average⟩ := given_earlier (𝒪 := 𝒪) hP ann hl hβ hk
  let seen (b : Input n T.modulus) (s : T.Att) :=
    (s, T.syndrome b (j + 1) l (s.1 + 1) s.2.1, fun t => b.read q (T.tuple P β k t))
  have averaged := average (fun b s => .pure (seen b s)) (fun b s =>
      (if s.1 + 1 < T.d then .pure (T.syndrome b (j + 1) l (s.1 + 1) s.2.1) else uniformLaw _).bind fun σ =>
        (uniformLaw _).map (s, σ, ·)) fun b s unused ann' syn => by
    refine (PMF.bind_pure_comp (fun κ => seen (b + κ) s) _).trans ?_
    simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def] using
      congrArg (PMF.map (s, ·)) (unused.map_reads ann' syn)
  exact (PMF.bind_congr_support fun e _ => (PMF.bind_pure_comp (seen (a + e)) _).symm).trans averaged

/-- Uniformity of the queries. -/
theorem bind_batchLaw (hk : k ≤ T.a) : ((uniformOnSet (T.fiber j (insert l (T.leads P β)))).bind fun e =>
    T.batchLaw 𝒪 ((a + e).read q ∘ T.lift (j + 1) l) P β k) = T.idealBatch 𝒪 P β k := by
  induction k with
  | zero => simp only [batchLaw, idealBatch, List.range_zero, List.foldl_nil, pmf]
  | succ k ih =>
    let step (s : T.Att) (u : (Fin n → ZMod q) × (Fin m → Fin n → ZMod q)) : PMF T.Att :=
      if s.1 + 1 = T.stage k then (uniformLaw _).bind fun ς => (pairLaw m q).bind fun x =>
        (𝒪 (T.form (s.1 + 1) ς x u)).map fun o => T.next (s.1 + 1) (T.tuple P β k) s
          ⟨ς, x, T.syms (s.1 + 1) (T.tuple P β k) s.2.1 ς x, T.form (s.1 + 1) ς x u, o⟩
      else .pure s
    have law := congrArg (PMF.bind · fun z => step z.1 z.2) (law_reads (𝒪 := 𝒪) hP ann hl hβ hk)
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def] at law
    simp only [batchLaw_succ]
    rw [idealBatch_succ, ← ih (Nat.le_of_succ_le hk), PMF.bind_bind]
    refine (PMF.bind_congr_support fun e he => PMF.bind_congr_support fun s hs => ?_).trans
      (law.trans (PMF.bind_congr_support fun e _ => PMF.bind_congr_support fun s _ => ?_))
    · obtain ⟨tuple, syn⟩ := torsion hP ann hl hβ hk (mem_of_mem_support_uniformOnSet he) (batch_of_mem hs)
      simp only [stepLaw, step]
      split_ifs with stage
      · rw [← stage, iterLaw]
        exact congrArg _ (funext fun ς => congrArg _ (funext fun x => by rw [inst_eq_form tuple syn]))
      · rfl
    · simp only [step]
      by_cases stage : s.1 + 1 = T.stage k
      · have le : s.1 + 1 ≤ T.d := stage ▸ (hP.valid.stage_mem hk).2.1
        simp only [← stage, ite_true]
        same_draws [idealIter, goodLaw] with ς x
        same_draws [← bind_form le ς (mem_support_pairLaw.1 hx) (T.syndrome (a + e) (j + 1) l (s.1 + 1) s.2.1)]
      · simp only [stage, ite_false, PMF.bind_const]

end

/-! ## Success of an attempt with uniform queries -/

private theorem coefSum_succ (i) : T.coefSum (i + 1) = T.coefSum i + T.coefBd (i + 1) := Finset.sum_range_succ ..

private theorem coefBd_nonneg (hT : T.Valid) (τ) : 0 ≤ T.coefBd τ := by
  unfold coefBd
  split_ifs
  exacts [sub_nonneg.2 (mod_cast hT.one_le), by positivity]

/-- `∑_(τ,t) b_(τ,t)² < β² - 1 + β²/(q² - 1) ≤ β²` -/
private theorem coefSum_lt (hT : T.Valid) : T.coefSum T.d < T.bsq := by
  have hq : (0 : ℝ) < q := mod_cast two_pos.trans_le hT.two_le_q
  have lt : (T.bsq : ℝ) + 1 ≤ q ^ 2 := mod_cast hT.lt
  have one_le : (1 : ℝ) ≤ T.bsq := mod_cast hT.one_le
  have pos : (0 : ℝ) < q ^ 2 - 1 := by linarith
  have geometric (i) (hi : i < T.d) : T.coefSum i < T.bsq / (q ^ 2 - 1) / (q ^ (T.d - (i + 1))) ^ 2 := by
    induction i with
    | zero =>
      rw [coefSum, Finset.sum_range_zero]
      positivity
    | succ i ih =>
      refine (coefSum_succ i).trans_lt ((add_lt_add_left (ih (by omega)) _).trans_eq ?_)
      rw [coefBd, ite_eq_right (by omega), show T.d - (i + 1) = T.d - (i + 1 + 1) + 1
        by omega, pow_succ (q : ℝ) (_ - _)]
      field
  obtain ⟨e, he⟩ : ∃ e, T.d = e + 1 := ⟨T.d - 1, by grind [hT.isLeast_d.1.1]⟩
  calc T.coefSum T.d = T.coefSum e + (T.bsq - 1) := by rw [he, coefSum_succ, coefBd, ite_eq_left he.symm]
    _ < T.bsq / (q ^ 2 - 1) + (T.bsq - 1) := by simpa [he] using geometric e (by omega)
    _ ≤ 1 + (T.bsq - 1) := by
        gcongr
        exact (div_le_one pos).2 (by linarith)
    _ = _ := by ring

open Classical in
private theorem next_fst (τ y) (s : T.Att) (e : T.Entry) :
    (T.next τ y s e).1 = if ∃ z ∈ e.answer, Hits T.bsq e.pair e.query z then s.1 + 1 else s.1 := by
  unfold next
  cases e.answer with
  | none => simp
  | some z => by_cases h : Hits T.bsq e.pair e.query z <;> simp [h, Option.filter]

variable [NeZero q]

/-- The sum `∑_t b_(τ,t)² ‖ŷ_t‖²` for a successful iteration. -/
private theorem sum_sq_le {τ x z} {y : Fin m → T.ZV} {A : Matrix (Fin n) (Fin m) (ZMod q)} {R : ℝ}
    (hz : Hits T.bsq x A z) (hτ : 1 ≤ τ) (hy : ∀ t, ‖hat T.width (y t)‖ ^ 2 ≤ R ∧ ∀ l, (q : ℤ) ^ (T.d - 1) ∣ y t l) :
    ∑ t, ‖((if τ = T.d ∧ t = x.1 then 0 else z t : ℤ) : ℝ) • hat T.width (T.shrink (T.d - τ) (y t))‖ ^ 2 ≤
      T.coefBd τ * R := by
  have R0 : 0 ≤ R := (sq_nonneg _).trans (hy x.1).1
  have q0 : (0 : ℝ) < q := mod_cast NeZero.pos q
  have short : ∑ t, (z t : ℝ) ^ 2 ≤ T.bsq := by simpa [Real.sqrt_le_sqrt_iff] using hz.1.1
  have shrunk (t) : ‖hat T.width (T.shrink (T.d - τ) (y t))‖ ^ 2 ≤ R / (q ^ (T.d - τ)) ^ 2 := by
    rw [le_div_iff₀' (by positivity), ← mul_pow, norm_hat_shrink (hy t).2 (by omega)]
    exact (hy t).1
  have coefs : ∑ t, ((if τ = T.d ∧ t = x.1 then 0 else z t : ℤ) : ℝ) ^ 2 ≤ T.coefBd τ * (q ^ (T.d - τ)) ^ 2 := by
    unfold coefBd
    split_ifs with last
    · have one_le : (1 : ℝ) ≤ z x.1 ^ 2 := mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs hz.2.2)
      have others : ∑ t ∈ Finset.univ.erase x.1, ((if τ = T.d ∧ t = x.1 then 0 else z t : ℤ) : ℝ) ^ 2 =
          ∑ t ∈ Finset.univ.erase x.1, (z t : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun t ht => by simp [Finset.ne_of_mem_erase ht]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x.1), others]
      simp [last]
      linarith
    · simpa [last, q0.ne'] using short
  calc _ ≤ ∑ t, ((if τ = T.d ∧ t = x.1 then 0 else z t : ℤ) : ℝ) ^ 2 * (R / (q ^ (T.d - τ)) ^ 2) :=
        Finset.sum_le_sum fun t _ => by grw [norm_smul, mul_pow, shrunk, Real.norm_eq_abs, sq_abs]
    _ ≤ T.coefBd τ * (q ^ (T.d - τ)) ^ 2 * (R / (q ^ (T.d - τ)) ^ 2) := by grw [← Finset.sum_mul, coefs]
    _ = _ := by field_simp

/-- The mean over the signs of the squared norm after a successful iteration. -/
private theorem tsum_signs_le {τ x z} {y : Fin m → T.ZV} {A : Matrix (Fin n) (Fin m) (ZMod q)} {R : ℝ}
    (hz : Hits T.bsq x A z) (hτ : 1 ≤ τ) (hy : ∀ t, ‖hat T.width (y t)‖ ^ 2 ≤ R ∧ ∀ l, (q : ℤ) ^ (T.d - 1) ∣ y t l)
    (v : T.ZV) : ∑' ς, uniformLaw (Fin m → Bool) ς * .ofReal (T.normHat (v + T.gain τ y ς x.1 z)) ≤
      .ofReal (T.normHat v) + .ofReal (T.coefBd τ * R) := by
  let w (t) := ((if τ = T.d ∧ t = x.1 then 0 else z t : ℤ) : ℝ) • hat T.width (T.shrink (T.d - τ) (y t))
  have signs (ς) : (T.normHat (v + T.gain τ y ς x.1 z) : ℝ) =
      ‖hat T.width v + ∑ t, (if ς t then 1 else -1 : ℝ) • w t‖ ^ 2 := by
    rw [normHat_eq, hat_add, gain, hat_sum]
    congr! 4 with t
    simp only [hat_smul, w, smul_smul, coef]
    split_ifs <;> simp
  simp only [signs, PMF.uniformOfFintype_apply, tsum_fintype]
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, sum_norm_add_signs_sq,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp),
    one_mul, normHat_eq]
  grw [ENNReal.ofReal_add_le, sum_sq_le hz hτ hy]

variable [NeZero m]

variable (T 𝒪) in
/-- The probability that an iteration succeeds. -/
private noncomputable def hit : ℝ := (goodLaw 𝒪).prob {y | ∃ z ∈ y.2.2, Hits T.bsq y.1 y.2.1 z}

open Classical in
private theorem tsum_good (u v : ℝ≥0∞) : ∑' y, goodLaw 𝒪 y * (if ∃ z ∈ y.2.2, Hits T.bsq y.1 y.2.1 z then u else v) =
    .ofReal (hit T 𝒪) * u + .ofReal (1 - hit T 𝒪) * v := by
  rw [hit, ← PMF.pr_compl, ← PMF.tsum_mul_indicator, ← PMF.tsum_mul_indicator, ← PMF.tsum_mul_add]
  refine tsum_congr fun y => congrArg _ ?_
  simp only [Set.indicator, Set.mem_compl_iff, Set.mem_ofPred_eq]
  split_ifs <;> simp

private theorem tsum_iter (τ y) (s : T.Att) (g : ℕ → ℝ≥0∞) :
    ∑' s', T.idealIter 𝒪 τ y s s' * g s'.1 = .ofReal (hit T 𝒪) * g (s.1 + 1) + .ofReal (1 - hit T 𝒪) * g s.1 := by
  simp only [idealIter, PMF.tsum_bind_mul, PMF.tsum_map_mul, next_fst, apply_ite g, tsum_good, PMF.tsum_mul_const]

/-- Given the pair, the query and the answer, the signs are independent and uniform. -/
private theorem tsum_iter_norm {τ y} {R : ℝ} (hτ : 1 ≤ τ)
    (hy : ∀ t, ‖hat T.width (y t)‖ ^ 2 ≤ R ∧ ∀ l, (q : ℤ) ^ (T.d - 1) ∣ y t l) (s : T.Att) (g : ℕ → ℝ≥0∞) :
    ∑' s', T.idealIter 𝒪 τ y s s' * (g s'.1 * .ofReal (T.normHat s'.2.1)) ≤
      .ofReal (hit T 𝒪) * (g (s.1 + 1) * (.ofReal (T.normHat s.2.1) + .ofReal (T.coefBd τ * R))) +
        .ofReal (1 - hit T 𝒪) * (g s.1 * .ofReal (T.normHat s.2.1)) := by
  have comm : T.idealIter 𝒪 τ y s = (goodLaw 𝒪).bind fun z => (uniformLaw (Fin m → Bool)).map fun ς =>
      T.next τ y s ⟨ς, z.1, T.syms τ y s.2.1 ς z.1, z.2.1, z.2.2⟩ := PMF.bind_comm ..
  rw [comm, PMF.tsum_bind_mul, ← tsum_good]
  refine PMF.tsum_mul_mono fun ⟨x, A, o⟩ _ => ?_
  rw [PMF.tsum_map_mul]
  split_ifs with h
  · obtain ⟨z, rfl, hz⟩ := h
    have success (ς c) : T.next τ y s ⟨ς, x, c, A, some z⟩ =
        (s.1 + 1, s.2.1 + T.gain τ y ς x.1 z, ⟨ς, x, c, A, some z⟩ :: s.2.2) := by simp [next, gain, Option.filter, hz]
    simp only [success, mul_left_comm _ (g _), ENNReal.tsum_mul_left]
    gcongr
    exact tsum_signs_le hz hτ hy _
  · have failure (ς c) : T.next τ y s ⟨ς, x, c, A, o⟩ = (s.1, s.2.1, ⟨ς, x, c, A, o⟩ :: s.2.2) :=
      (next_cases ..).resolve_right fun ⟨z, answer, hz, _⟩ => h ⟨z, answer, hz⟩
    simp only [failure, PMF.tsum_mul_const, le_rfl]

private theorem tsum_batch_succ (k) (g : ℕ → ℝ≥0∞) : ∑' s, T.idealBatch 𝒪 P β (k + 1) s * g s.1 =
    ∑' s, T.idealBatch 𝒪 P β k s *
      if s.1 + 1 = T.stage k then .ofReal (hit T 𝒪) * g (s.1 + 1) + .ofReal (1 - hit T 𝒪) * g s.1 else g s.1 := by
  rw [idealBatch_succ, PMF.tsum_bind_mul]
  refine tsum_congr fun s => congrArg _ ?_
  split_ifs
  exacts [tsum_iter .., PMF.tsum_pure_mul ..]

/-- Given that `i` stages have succeeded, the mean of `‖ŵ - ŵ^(0)‖²` is at most `∑_(τ ≤ i) ∑_t b_(τ,t)² R_j`. -/
private theorem tsum_batch_norm (hP : T.Ready j P) (hβ : β < T.μ) {k} (hk : k ≤ T.a) (g : ℕ → ℝ≥0∞) :
    ∑' s, T.idealBatch 𝒪 P β k s * (g s.1 * .ofReal (T.normHat s.2.1)) ≤
      ∑' s, T.idealBatch 𝒪 P β k s * (g s.1 * .ofReal (T.coefSum s.1 * T.R j)) := by
  have R0 : (0 : ℝ) ≤ T.R j := mod_cast (hP.valid.R_pos j).le
  have split (i) : ENNReal.ofReal (T.coefSum (i + 1) * T.R j) =
      .ofReal (T.coefSum i * T.R j) + .ofReal (T.coefBd (i + 1) * T.R j) := by
    have sum : 0 ≤ T.coefSum i := Finset.sum_nonneg fun _ _ => coefBd_nonneg hP.valid _
    rw [coefSum_succ, add_mul, ENNReal.ofReal_add (mul_nonneg sum R0) (mul_nonneg (coefBd_nonneg hP.valid _) R0)]
  induction k generalizing g with
  | zero => simp [idealBatch, normHat]
  | succ k ih =>
    have tuple (t) : ‖hat T.width (T.tuple P β k t)‖ ^ 2 ≤ T.R j := by
      obtain ⟨y, hy, e⟩ := hP.tuple hβ hk t
      rw [e, ← normHat_eq]
      exact_mod_cast (hP.member y hy).norm
    let g' (i) := if i + 1 = T.stage k then .ofReal (hit T 𝒪) * g (i + 1) + .ofReal (1 - hit T 𝒪) * g i else g i
    let new (i) := if i + 1 = T.stage k then .ofReal (hit T 𝒪) * (g (i + 1) * .ofReal (T.coefBd (i + 1) * T.R j)) else 0
    rw [tsum_batch_succ k fun i => g i * .ofReal (T.coefSum i * T.R j), idealBatch_succ, PMF.tsum_bind_mul]
    calc _ ≤ ∑' s, T.idealBatch 𝒪 P β k s * (g' s.1 * .ofReal (T.normHat s.2.1) + new s.1) := by
          refine PMF.tsum_mul_mono fun s _ => ?_
          simp only [g', new]
          split_ifs with stage
          · grw [tsum_iter_norm (by omega) fun t => ⟨tuple t, hP.dvd_tuple hβ hk t⟩, ← stage]
            exact le_of_eq (by ring)
          · rw [PMF.tsum_pure_mul, add_zero]
      _ ≤ ∑' s, T.idealBatch 𝒪 P β k s * (g' s.1 * .ofReal (T.coefSum s.1 * T.R j) + new s.1) := by
          grw [PMF.tsum_mul_add, PMF.tsum_mul_add, ih (by omega) g']
      _ = _ := by
          refine tsum_congr fun s => congrArg _ ?_
          simp only [g', new, split]
          split_ifs <;> ring

variable (T 𝒪 P β) in
/-- The probability that `i` stages have succeeded after `k` tuples. -/
private noncomputable def reached (k i : ℕ) : ℝ := (T.idealBatch 𝒪 P β k).prob {s | s.1 = i}

private theorem reached_succ {k i} (e : i + 1 = T.stage k) :
    reached T 𝒪 P β (k + 1) (i + 1) = reached T 𝒪 P β k (i + 1) + hit T 𝒪 * reached T 𝒪 P β k i ∧
      reached T 𝒪 P β (k + 1) i = (1 - hit T 𝒪) * reached T 𝒪 P β k i := by
  have nonneg (k i) : 0 ≤ reached T 𝒪 P β k i := PMF.pr_nonneg ..
  have hit₀ : 0 ≤ hit T 𝒪 := PMF.pr_nonneg ..
  have hit₁ : 0 ≤ 1 - hit T 𝒪 := sub_nonneg.2 (PMF.pr_le_one ..)
  have tsum_eq (k i) : .ofReal (reached T 𝒪 P β k i) = ∑' s, T.idealBatch 𝒪 P β k s * if s.1 = i then 1 else 0 :=
    (PMF.tsum_mul_ite ..).symm
  rw [← ENNReal.ofReal_eq_ofReal_iff (nonneg ..) (add_nonneg (nonneg ..) (mul_nonneg hit₀ (nonneg ..))),
    ← ENNReal.ofReal_eq_ofReal_iff (nonneg ..) (mul_nonneg hit₁ (nonneg ..)),
    ENNReal.ofReal_add (nonneg ..) (mul_nonneg hit₀ (nonneg ..)), ENNReal.ofReal_mul hit₀, ENNReal.ofReal_mul hit₁]
  simp only [tsum_eq]
  rw [tsum_batch_succ k fun s => if s = i + 1 then 1 else 0, tsum_batch_succ k fun s => if s = i then 1 else 0]
  simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← e]
  refine ⟨tsum_congr fun s => ?_, tsum_congr fun s => ?_⟩
  all_goals by_cases c : s.1 = i <;> simp [c, mul_comm]

/-- The first `r` iterations of the stage `i + 1`. -/
private theorem reached_add (hT : T.Valid) (i) {r} (hr : r ≤ T.a₀) :
    (1 - (1 - hit T 𝒪) ^ r) * reached T 𝒪 P β (i * T.a₀) i ≤ reached T 𝒪 P β (i * T.a₀ + r) (i + 1) ∧
      reached T 𝒪 P β (i * T.a₀ + r) i = (1 - hit T 𝒪) ^ r * reached T 𝒪 P β (i * T.a₀) i := by
  induction r with
  | zero => simpa [reached] using PMF.pr_nonneg ..
  | succ r ih =>
    obtain ⟨won, pending⟩ := ih (by omega)
    have stage : i + 1 = T.stage (i * T.a₀ + r) := (hT.stage_of_mem_range' hr (by simp)).symm
    rw [← add_assoc, (reached_succ stage).1, (reached_succ stage).2, pending, pow_succ]
    exact ⟨by linarith, by ring⟩

/-- With probability at least `δ₁/2` all stages succeed. -/
private theorem le_pr_stages (hT : T.Valid) (h𝒪 : (T.δ₁ : ℝ) ≤ hit T 𝒪) : (T.δ₁ / 2 : ℝ) ≤ reached T 𝒪 P β T.a T.d := by
  have two_le : 2 ≤ T.d := hT.isLeast_d.1.1
  have miss : 0 ≤ 1 - hit T 𝒪 := sub_nonneg.2 (PMF.pr_le_one ..)
  have small : (1 - hit T 𝒪) ^ T.a₀ ≤ 1 / (2 * T.d) :=
    calc _ ≤ (1 - T.δ₁ : ℝ) ^ T.a₀ := by gcongr
      _ ≤ _ := by simpa using (Rat.cast_le (K := ℝ)).2 hT.pow_a₀_le
  have stages (i) : 1 - i / (2 * T.d) ≤ reached T 𝒪 P β (i * T.a₀) i := by
    induction i with
    | zero => simp [reached, idealBatch, PMF.prob]
    | succ i ih =>
      have step := (reached_add (𝒪 := 𝒪) (P := P) (β := β) hT i le_rfl).1
      have le_one : reached T 𝒪 P β (i * T.a₀) i ≤ 1 := PMF.pr_le_one ..
      have fails : (1 - hit T 𝒪) ^ T.a₀ * reached T 𝒪 P β (i * T.a₀) i ≤ 1 / (2 * T.d) :=
        (mul_le_of_le_one_right (pow_nonneg miss _) le_one).trans small
      rw [add_mul, one_mul, Nat.cast_succ, add_div]
      linarith
  have half : 1 / 2 ≤ reached T 𝒪 P β ((T.d - 1) * T.a₀) (T.d - 1) := by
    refine le_trans ?_ (stages _)
    rw [Nat.cast_sub (by omega), le_sub_comm, div_le_iff₀ (by positivity)]
    push_cast
    linarith
  have last := (reached_add (𝒪 := 𝒪) (P := P) (β := β) hT (T.d - 1) hT.a₀_pos).1
  rw [Nat.sub_add_cancel (by omega)] at last
  calc (T.δ₁ / 2 : ℝ) = T.δ₁ * (1 / 2) := by ring
    _ ≤ hit T 𝒪 * reached T 𝒪 P β ((T.d - 1) * T.a₀) (T.d - 1) := by
        gcongr
        exact PMF.pr_nonneg ..
    _ ≤ _ := by simpa [Tw.a] using last

/-- Markov's inequality: all stages succeed, but `w` is too long. -/
private theorem pr_long_le (hP : T.Ready j P) (hβ : β < T.μ) :
    (T.idealBatch 𝒪 P β T.a).prob {s | s.1 = T.d ∧ ¬T.Wins (j + 1) s} ≤ reached T 𝒪 P β T.a T.d / (1 + T.ω / 2) := by
  have hT := hP.valid
  have bsq_eq : (T.bsq : ℝ) = (1 - T.ω) * q ^ 2 := mod_cast hT.bsq_eq
  have b0 : (0 : ℝ) < (1 - T.ω) * q ^ 2 := bsq_eq ▸ mod_cast hT.one_le
  have nonneg : 0 ≤ reached T 𝒪 P β T.a T.d := PMF.pr_nonneg ..
  have threshold : ((T.ϑ * q ^ 2 * T.R j : ℚ) : ℝ) = (1 + T.ω / 2) * ((1 - T.ω) * q ^ 2 * T.R j) := by
    rw [ϑ]
    push_cast
    ring
  have mean_lt : T.coefSum T.d * T.R j < (1 - T.ω) * q ^ 2 * T.R j :=
    mul_lt_mul_of_pos_right (bsq_eq ▸ coefSum_lt hT) (mod_cast hT.R_pos j)
  have mean : ∑' s, T.idealBatch 𝒪 P β T.a s * ((if s.1 = T.d then 1 else 0) * .ofReal (T.normHat s.2.1)) ≤
      .ofReal (reached T 𝒪 P β T.a T.d * ((1 - T.ω) * q ^ 2 * T.R j)) := by
    rw [ENNReal.ofReal_mul nonneg, reached, ← PMF.tsum_mul_indicator]
    refine (tsum_batch_norm hP hβ le_rfl fun i => if i = T.d then 1 else 0).trans (PMF.tsum_mul_mono fun s _ => ?_)
    split_ifs with all
    · rw [Set.indicator_of_mem (by exact all), one_mul, all]
      grw [mean_lt]
    · simp
  refine (PMF.pr_le_of_tsum_mul_le (t := (1 + T.ω / 2) * ((1 - T.ω) * q ^ 2 * T.R j)) (by positivity) (by positivity)
    mean ?_).trans_eq (by generalize (1 - T.ω : ℝ) * q ^ 2 = b at b0; field_simp)
  rintro s ⟨all, long⟩
  rw [ite_eq_left all, one_mul, ← threshold]
  gcongr
  exact (not_le.1 fun short => long ⟨all, short⟩).le

/-- P02, proof of Lemma 11.9: the attempt succeeds with probability at least `g`. -/
theorem le_pr_idealBatch (h𝒪 : (T.δ₁ : ℝ) ≤ (goodLaw 𝒪).prob {y | ∃ z ∈ y.2.2, Hits T.bsq y.1 y.2.1 z})
    (hP : T.Ready j P) (hβ : β < T.μ) : (T.g : ℝ) ≤ (T.idealBatch 𝒪 P β T.a).prob {s | T.Wins (j + 1) s} := by
  have ω0 : (0 : ℝ) < T.ω := mod_cast hP.valid.ω_pos
  have ω1 : (T.ω : ℝ) < 1 := mod_cast hP.valid.ω_lt_one
  have stages : (T.δ₁ / 2 : ℝ) ≤ reached T 𝒪 P β T.a T.d := le_pr_stages hP.valid h𝒪
  have markov : 1 / (1 + T.ω / 2 : ℝ) ≤ 1 - T.ω / 3 := by
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) ≤ 1 + T.ω * (1 - T.ω) / 6 := le_add_of_nonneg_right (by positivity [sub_pos.2 ω1])
      _ = _ := by ring
  set μ := T.idealBatch 𝒪 P β T.a
  have long : μ.prob {s | s.1 = T.d ∧ ¬T.Wins (j + 1) s} ≤ reached T 𝒪 P β T.a T.d * (1 - T.ω / 3) := by
    grw [pr_long_le hP hβ, div_eq_mul_one_div, markov]
    exact PMF.pr_nonneg ..
  have split : reached T 𝒪 P β T.a T.d ≤ μ.prob {s | s.1 = T.d ∧ ¬T.Wins (j + 1) s} + μ.prob {s | T.Wins (j + 1) s} :=
    (μ.pr_mono fun s all => (em _).symm.imp_left fun long => ⟨all, long⟩).trans (μ.pr_union_le ..)
  calc (T.g : ℝ) = T.δ₁ / 2 * (T.ω / 3) := by
        rw [g]
        push_cast
        ring
    _ ≤ reached T 𝒪 P β T.a T.d * (T.ω / 3) := by gcongr
    _ ≤ _ := by linarith

end QL.P02.Tw
