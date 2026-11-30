/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Tower.Inv
import QL.P02.Sis.Comb

/-! # Paper 2, Lemma 11.9: the distributions of the records; (Periodicity) -/

public section

namespace QL.P02.Tw

open Alg
open Common hiding latticeOf

variable {n m q : ℕ} {T : Tw n m q} {E : T.Sym → Fin n → ZMod q} {ev : T.ZV → Fin n → ZMod q} {P : List T.Led}
  {β k j : ℕ} {s : T.Att} {log : T.Log} {L : List (Fin T.mb)} {o : List T.Led × T.Log} {S : T.State} [NeZero q]

/-! ## The lattice that contains the vectors that are read -/

variable (T) in
/-- The vectors `f_l = F̂_l` at a point of the run; no attempt has been made for the indices in `U`. -/
structure Frame (F : Fin T.mb → T.ZV) (U : Set (Fin T.mb)) (log : T.Log) : Prop where
  diag : ∀ l, 1 ≤ F l l * T.width l
  tri : ∀ l l', l < l' → F l l' = 0
  mods : ∀ l, Pi.single l (T.modulus l : ℤ) ∈ Submodule.span ℤ (Set.range F)
  fresh : ∀ l ∈ U, F l = Pi.single l (T.modulus l : ℤ)
  reads : ∀ c ∈ T.reads log, c ∈ Submodule.span ℤ (Set.range F)

theorem frame_first (hT : T.Valid) : ∃ F, T.Frame F {l | 0 < T.level l} [] ∧ ∀ y ∈ T.first, F y.1 = y.2 := by
  have pow := hT.pow_E T.js.zero_le
  have hq : (1 : ℚ) ≤ q := mod_cast NeZero.pos q
  have hr : (1 : ℚ) ≤ T.ϱ₀ := mod_cast hT.one_le_ϱ₀
  refine ⟨fun l => Pi.single l (if T.level l = 0 then q ^ (T.E 0 - 1) else T.modulus l), ⟨fun l => ?_,
    fun l l' h => Pi.single_eq_of_ne h.ne' _, fun l => ?_, fun l hl => ?_, by simp [reads]⟩, ?_⟩
  · rw [Pi.single_eq_same]
    split_ifs with h
    · simpa [hT.lead_mul_width T.js.zero_le h] using hr
    · simpa using (one_le_mul_of_one_le_of_one_le hq hr).trans (hT.le_modulus_mul l)
  · have multiple : Pi.single l (T.modulus l : ℤ) = (if T.level l = 0 then q else 1 : ℤ) •
        (Pi.single l (if T.level l = 0 then q ^ (T.E 0 - 1) else T.modulus l) : T.ZV) := by
      rw [← Pi.single_smul]
      split_ifs with h
      · simp [modulus, h, pow]
      · rw [one_smul]
    exact multiple ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · rw [ite_eq_right hl.ne']
  · simp +contextual [first, mem_indices]

/-- The vector `f_l` of an index for which no attempt has been made is replaced by `G`. -/
private theorem Frame.update {q : ℕ} {T : Tw n m q} {log : T.Log} {F U log'} (hF : T.Frame F U log) {l} (hl : l ∈ U)
    {G : T.ZV} (diag : 1 ≤ G l * T.width l) (tri : ∀ l', l < l' → G l' = 0)
    (mod : Pi.single l (T.modulus l : ℤ) ∈ Submodule.span ℤ (Set.range (Function.update F l G)))
    (reads : ∀ c ∈ T.reads log', c ∈ T.reads log ∨ c ∈ Submodule.span ℤ (Set.range (Function.update F l G))) :
    T.Frame (Function.update F l G) (U \ {l}) log' := by
  have le : Submodule.span ℤ (Set.range F) ≤ .span ℤ (Set.range (Function.update F l G)) := by
    rw [Submodule.span_le]
    rintro _ ⟨l', rfl⟩
    obtain rfl | ne := eq_or_ne l' l
    · exact hF.fresh _ hl ▸ mod
    · exact Submodule.subset_span ⟨l', Function.update_of_ne ne ..⟩
  have all {p : Fin T.mb → T.ZV → Prop} (new : p l G) (old : ∀ l', p l' (F l')) (l') : p l'
    (Function.update F l G l') :=
    Function.forall_update_iff F p |>.2 ⟨new, fun l' _ => old l'⟩ l'
  exact {
    diag := all (p := fun l c => 1 ≤ c l * T.width l) diag hF.diag
    tri := all (p := fun l c => ∀ l', l < l' → c l' = 0) tri hF.tri
    mods := fun l' => le (hF.mods l')
    fresh := fun l' h => (Function.update_of_ne h.2 ..).trans (hF.fresh l' h.1)
    reads := fun c hc => (reads c hc).elim (fun h => le (hF.reads c h)) id }

/-- A vector `G` with `u G = q^e w` and `1 ≤ u ≤ u_l` can serve as `f_l`. -/
private theorem triangular_of_smul {l : Fin T.mb} (hl : T.level l = j + 1) {v G : T.ZV} (hv : v ∈ T.under (j + 1))
    {u : ℤ} {e : ℕ} (pos : 1 ≤ u) (le : (u : ℚ) ≤ q ^ T.E (j + 1) * T.width l)
    (hu : u • G = (q : ℤ) ^ e • (T.start (j + 1) l + v)) : 1 ≤ G l * T.width l ∧ ∀ l', l < l' → G l' = 0 := by
  refine ⟨?_, fun l' lt => ?_⟩
  · have entry : u * G l = q ^ e * q ^ T.E (j + 1) := by simpa [start, hv.2 l hl.ge] using congrFun hu l
    have u0 : (0 : ℚ) < u := mod_cast pos
    refine le_of_mul_le_mul_left ?_ u0
    calc (u : ℚ) * 1 ≤ (q ^ T.E (j + 1) * T.width l) * q ^ e := by
          gcongr
          exacts [u0.le.trans le, one_le_pow₀ (mod_cast NeZero.pos q)]
      _ = ((q ^ e * q ^ T.E (j + 1) : ℤ) : ℚ) * T.width l := by push_cast; ring
      _ = _ := by rw [← entry, Int.cast_mul, mul_assoc]
  · have entry : u * G l' = 0 := by
      simpa [start, lt.ne', hv.2 l' (hl.ge.trans (level_mono lt.le))] using congrFun hu l'
    exact (mul_eq_zero.1 entry).resolve_left (by omega)

section
variable {l : Fin T.mb} (h : T.Batch E P β T.a s) (hP : T.Ready j P) (hβ : β < T.μ) (hl : T.level l = j + 1)
include h hP hβ hl

/-- The vector `f_l` after the attempt for `l`: a multiple `u G` is `q^(d - i - 1) w`. -/
private theorem Batch.exists_vector :
    ∃ (G : T.ZV) (u : ℤ), (T.Wins (j + 1) s → G = T.result (j + 1) l s.2.1) ∧ 1 ≤ G l * T.width l ∧
      (∀ l', l < l' → G l' = 0) ∧ u • G = (q : ℤ) ^ (T.d - s.1 - 1) • (T.start (j + 1) l + s.2.1) := by
  have under := (h.under le_rfl hP hβ).1
  have q1 : (1 : ℤ) ≤ q := mod_cast NeZero.pos q
  have pos : 1 ≤ (if j + 1 ≤ T.js then q else 1 : ℤ) := by split_ifs <;> omega
  have unit : q ^ T.E (j + 1) * T.width l = (if j + 1 ≤ T.js then q else 1 : ℤ) := by simp [pow_mul_width hl]
  by_cases win : T.Wins (j + 1) s
  · have hu : (if j + 1 ≤ T.js then q else 1 : ℤ) • T.result (j + 1) l s.2.1 =
        (q : ℤ) ^ (T.d - s.1 - 1) • (T.start (j + 1) l + s.2.1) := by
      rw [smul_result hP.valid under]
      simp [win.1]
    obtain ⟨diag, tri⟩ := triangular_of_smul hl under pos unit.ge hu
    exact ⟨_, _, fun _ => rfl, diag, tri, hu⟩
  · obtain ⟨diag, tri⟩ := triangular_of_smul hl under le_rfl (unit ▸ Int.cast_le.2 pos) (one_smul ..)
    exact ⟨_, 1, fun h => (win h).elim, diag, tri, one_smul ..⟩

omit [NeZero q] in
/-- A lattice that contains the list and `q^(d - i - 1) w` contains `q_l e_l` and the vectors that are read. -/
private theorem Batch.mem_of_mem {Z : Submodule ℤ T.ZV}
    (top : (q : ℤ) ^ (T.d - s.1 - 1) • (T.start (j + 1) l + s.2.1) ∈ Z) (list : ∀ y ∈ P, y.2 ∈ Z) :
    Pi.single l (T.modulus l : ℤ) ∈ Z ∧ ∀ c ∈ T.readsAtt s, T.lift (j + 1) l c ∈ Z := by
  have tuple (i) (hi : i < T.a) (t) : T.tuple P β i t ∈ Z := by
    obtain ⟨y, hy, e⟩ := hP.tuple hβ hi t
    exact e ▸ list y hy
  obtain ⟨last, reads⟩ := h.read hP.valid le_rfl (Z := Z.toAddSubgroup) fun i hi t =>
    ⟨tuple i hi t, hP.dvd_tuple hβ hi t⟩
  have multiple {τ} (h : τ ≤ s.1 + 1) (h' : τ ≤ T.d) : (q : ℤ) ^ (T.d - τ) • (T.start (j + 1) l + s.2.1) ∈ Z := by
    rw [show T.d - τ = T.d - τ - (T.d - s.1 - 1) + (T.d - s.1 - 1) by omega, pow_add, mul_smul]
    exact Z.smul_mem _ top
  have two_le : 2 ≤ T.d := hP.valid.isLeast_d.1.1
  refine ⟨?_, fun c hc => ?_⟩
  · have start : (q : ℤ) ^ (T.d - 1) • T.start (j + 1) l ∈ Z := by
      simpa using Z.sub_mem (multiple (τ := 1) (by omega) (by omega)) last
    convert Z.smul_mem q start using 1
    rw [smul_smul, Tw.start, ← Pi.single_smul, ← pow_succ', Nat.sub_add_cancel (by omega), modulus_of_level hl]
    simp [pow_add, mul_comm]
  · obtain ⟨τ, φ, -, le, le', fst, snd⟩ := reads c hc
    convert Z.add_mem (Z.smul_mem φ (multiple le le')) snd using 1
    rw [smul_smul, ← fst, smul_add, add_add_sub_cancel, lift]

end

theorem Lev.frame (h : T.Lev ev P (j + 1) log L o) (hP : T.Ready j P) (hL : L.Nodup)
    (lev : ∀ l ∈ L, T.level l = j + 1) {F} (hF : T.Frame F {l | j < T.level l} log) (old : ∀ y ∈ P, F y.1 = y.2) :
    ∃ F, T.Frame F {l | j < T.level l ∧ l ∉ L} o.2 ∧ (∀ y ∈ P, F y.1 = y.2) ∧ ∀ y ∈ o.1, F y.1 = y.2 := by
  induction h with
  | nil => exact ⟨F, by simpa using hF, old, by simp⟩
  | skip _ ih =>
    obtain ⟨F, hF, h⟩ := ih hL.of_append_left fun l hl => lev l (List.mem_append_left _ hl)
    exact ⟨F, { hF with fresh := fun l hl => hF.fresh l ⟨hl.1, fun h => hl.2 (List.mem_append_left _ h)⟩ }, h⟩
  | @attempt L l s β s' hs lt hβ hb ih =>
    obtain ⟨F, hF, old, new⟩ := ih hL.of_append_left fun l hl => lev l (List.mem_append_left _ hl)
    have hl : T.level l = j + 1 := lev l (by simp)
    have nl : l ∉ L := fun h => (List.nodup_append.1 hL).2.2 l h l (by simp) rfl
    obtain ⟨G, u, win, diag, tri, hu⟩ := hb.exists_vector hP hβ hl
    have old' : ∀ y ∈ P, Function.update F l G y.1 = y.2 := fun y hy =>
      (Function.update_of_ne (by grind [(hP.member y hy).level]) ..).trans (old y hy)
    have new' : ∀ y ∈ s.1, Function.update F l G y.1 = y.2 := fun y hy =>
      (Function.update_of_ne (by grind [(hs.result y hy).1]) ..).trans (new y hy)
    have top : u • G ∈ Submodule.span ℤ (Set.range (Function.update F l G)) :=
      Submodule.smul_mem _ u (Submodule.subset_span ⟨l, Function.update_self ..⟩)
    rw [hu] at top
    obtain ⟨mod, reads⟩ := hb.mem_of_mem hP hβ hl top fun y hy => Submodule.subset_span ⟨_, old' y hy⟩
    have hF' : T.Frame (Function.update F l G) ({l | j < T.level l ∧ l ∉ L} \ {l}) (T.record (j + 1) l s (β, s')).2 :=
      by
      refine hF.update (show _ ∧ _ from ⟨by omega, nl⟩) diag tri mod ?_
      rintro _ ⟨x, hx, c, hc, rfl⟩
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [.inr (hl ▸ reads c hc), .inl ⟨x, hx, c, hc, rfl⟩]
    refine ⟨_, { hF' with fresh := fun l' h => hF'.fresh l' (by simpa [and_assoc] using h) }, old', ?_⟩
    rcases fst_record l s (β, s') with e | ⟨c, e⟩ <;> rw [e]
    · exact new'
    · exact List.forall_mem_append.2 ⟨new', by simp [win c]⟩

/-- The vectors `f_l = F̂_l` in the proof of (Periodicity). -/
theorem Run.exists_frame (hT : T.Valid) (h : T.Run ev k S) (e : S.1 = k) (hk : k ≤ T.js + 1) :
    ∃ F, T.Frame F {l | k < T.level l} S.2.2 ∧ ∀ y ∈ S.2.1, F y.1 = y.2 := by
  induction k generalizing S with
  | zero =>
    cases h
    exact frame_first hT
  | succ k ih =>
    obtain ⟨S', run, e', lev, -⟩ := h.of_complete e
    obtain ⟨F, hF, old⟩ := ih run e' (by omega)
    obtain ⟨F', hF', -, new⟩ :=
      lev.frame (run.ready hT e' (by omega)) (sorted_indices _).nodup (fun _ => mem_indices.1) hF old
    refine ⟨F', { hF' with fresh := fun l hl => hF'.fresh l ⟨Nat.lt_of_succ_lt hl, fun h => ?_⟩ }, new⟩
    exact hl.ne' (mem_indices.1 h)

/-! ## The distributions -/

variable [NeZero m] {𝒪 : SisOrc n m q}

theorem step_of_mem {i s'} (h : s' ∈ (T.stepLaw 𝒪 E P β i s).support) : T.Step E P β i s s' := by
  unfold stepLaw at h
  split_ifs at h with e
  · simp only [iterLaw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
    obtain ⟨ς, -, x, hx, o, -, rfl⟩ := h
    exact .inr ⟨e, ς, x, o, mem_support_pairLaw.1 hx, rfl⟩
  · exact .inl (by simpa using h)

theorem batchLaw_succ (k) : T.batchLaw 𝒪 E P β (k + 1) = (T.batchLaw 𝒪 E P β k).bind (T.stepLaw 𝒪 E P β k) := by
  simp only [batchLaw, List.range_succ, pmf]

theorem levelLaw_concat (l) :
    T.levelLaw 𝒪 ev P j log (L ++ [l]) = (T.levelLaw 𝒪 ev P j log L).bind (T.tryLaw 𝒪 ev P j l) := by
  simp only [levelLaw, pmf]

theorem runLaw_succ (k) : T.runLaw 𝒪 ev (k + 1) = (T.runLaw 𝒪 ev k).bind (T.roundLaw 𝒪 ev (k + 1)) := by
  simp only [runLaw, List.range'_1_concat, add_comm 1 k, pmf]

theorem batch_of_mem (h : s ∈ (T.batchLaw 𝒪 E P β k).support) : T.Batch E P β k s := by
  induction k generalizing s with
  | zero =>
    obtain rfl : s = _ := (PMF.mem_support_pure_iff ..).1 h
    exact .zero
  | succ k ih =>
    rw [batchLaw_succ, PMF.mem_support_bind_iff] at h
    obtain ⟨s', before, step⟩ := h
    exact (ih before).succ (step_of_mem step)

theorem try_of_mem {l s s'} (h : s' ∈ (T.tryLaw 𝒪 ev P j l s).support) : ¬s.1.length < T.target j ∧ s' = s ∨
    s.1.length < T.target j ∧ ∃ o ∈ (T.attLaw 𝒪 (ev ∘ T.lift j l) P).support, T.record j l s o = s' := by
  unfold tryLaw at h
  split_ifs at h with e
  exacts [.inr ⟨e, (PMF.mem_support_map_iff ..).1 h⟩, .inl ⟨e, by simpa using h⟩]

theorem round_of_mem {S'} (h : S' ∈ (T.roundLaw 𝒪 ev j S).support) : S.1 + 1 ≠ j ∧ S' = S ∨
    S.1 + 1 = j ∧ ∃ o ∈ (T.levelLaw 𝒪 ev S.2.1 j S.2.2 (T.indices j)).support, T.close j o = S' := by
  unfold roundLaw at h
  split_ifs at h with e
  exacts [.inr ⟨e, (PMF.mem_support_map_iff ..).1 h⟩, .inl ⟨e, by simpa using h⟩]

theorem lev_of_mem (hT : T.Valid) (h : o ∈ (T.levelLaw 𝒪 ev P j log L).support) : T.Lev ev P j log L o := by
  refine PMF.foldlM_induction (T.Lev ev P j log) .nil (fun u l s _ hs s' h' => ?_) o h
  obtain ⟨-, rfl⟩ | ⟨e, o, ho, rfl⟩ := try_of_mem h'
  · exact hs.skip
  · simp only [attLaw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ho
    obtain ⟨β, hβ, s', hs', rfl⟩ := ho
    exact hs.attempt e ((mem_support_uniformBelow hT.μ_pos).1 hβ) (batch_of_mem hs')

theorem run_of_mem (hT : T.Valid) (h : S ∈ (T.runLaw 𝒪 ev k).support) : T.Run ev k S := by
  induction k generalizing S with
  | zero =>
    obtain rfl : S = _ := (PMF.mem_support_pure_iff ..).1 h
    exact .zero
  | succ k ih =>
    rw [runLaw_succ, PMF.mem_support_bind_iff] at h
    obtain ⟨S', before, round⟩ := h
    obtain ⟨-, rfl⟩ | ⟨e, o, ho, rfl⟩ := round_of_mem round
    exacts [(ih before).skip, (ih before).round (by omega) (lev_of_mem hT ho)]

private theorem reads_subset_of_mem_tryLaw {l s s'} (h : s' ∈ (T.tryLaw 𝒪 ev P j l s).support) :
    T.reads s.2 ⊆ T.reads s'.2 := by
  obtain ⟨-, rfl⟩ | ⟨-, o, -, rfl⟩ := try_of_mem h
  exacts [le_rfl, fun c ⟨x, hx, h⟩ => ⟨x, List.mem_cons_of_mem _ hx, h⟩]

private theorem local_iterLaw (τ y s) : Local (T.iterLaw 𝒪 · τ y s) T.readsAtt := by
  intro E E' s' agree
  simp only [iterLaw, PMF.bind_apply, PMF.map_apply]
  refine tsum_congr fun ς => congrArg _ (tsum_congr fun x => congrArg _ ?_)
  by_cases same : T.inst E (T.syms τ y s.2.1 ς x) = T.inst E' (T.syms τ y s.2.1 ς x)
  · rw [same]
  · have ne (A o) : s' ≠ T.next τ y s ⟨ς, x, T.syms τ y s.2.1 ς x, A, o⟩ := by
      rintro rfl
      exact same (Matrix.ext fun i t => congrFun (agree _ (readsAtt_next .. ▸ .inl ⟨t, rfl⟩)) i)
    simp [ne]

theorem local_batchLaw : Local (T.batchLaw 𝒪 · P β k) T.readsAtt := by
  refine Local.foldlM (κ := fun E s i => T.stepLaw 𝒪 E P β i s) (fun s i => ?_) (fun E s i s' h => ?_) _ _
  · unfold stepLaw
    split_ifs
    exacts [local_iterLaw (T := T) _ _ s, .const _ _]
  · obtain rfl | ⟨-, ς, x, o, -, rfl⟩ := step_of_mem h
    exacts [le_rfl, readsAtt_next .. ▸ Set.subset_union_right]

private theorem local_attLaw : Local (T.attLaw 𝒪 · P) fun o => T.readsAtt o.2 :=
  (Local.const _ fun _ => ∅).bind (fun _ => local_batchLaw.map fun _ => le_rfl) fun _ _ _ _ => Set.empty_subset _

private theorem local_tryLaw {l : Fin T.mb} (hl : T.level l = j) (s) :
    Local (T.tryLaw 𝒪 · P j l s) fun o => T.reads o.2 := by
  unfold tryLaw
  split_ifs
  · have att : Local (fun ev => T.attLaw 𝒪 (ev ∘ T.lift j l) P) fun o => T.lift j l '' T.readsAtt o.2 :=
      Local.comp (K := (T.attLaw 𝒪 · P)) (rd := fun o => T.readsAtt o.2) local_attLaw _
    refine att.map ?_
    rintro o _ ⟨c, hc, rfl⟩
    exact ⟨(l, o), List.mem_cons_self, c, hc, by rw [hl]⟩
  · exact .const _ _

theorem local_levelLaw (lev : ∀ l ∈ L, T.level l = j) : Local (T.levelLaw 𝒪 · P j log L) fun o => T.reads o.2 := by
  induction L using List.reverseRecOn with
  | nil => exact .const _ _
  | append_singleton L l ih =>
    simp only [levelLaw_concat]
    exact (ih fun l hl => lev l (by simp [hl])).bind (local_tryLaw (lev l (by simp))) fun _ _ _ =>
      reads_subset_of_mem_tryLaw

/-- P02, proof of Lemma 11.9: the probability of the records depends only on the elements read. -/
theorem local_runLaw : Local (T.runLaw 𝒪 · k) fun S => T.reads S.2.2 := by
  refine Local.foldlM (κ := fun E s j => T.roundLaw 𝒪 E j s) (fun s j => ?_) (fun E s j s' h => ?_) _ _
  · unfold roundLaw
    split_ifs
    exacts [(local_levelLaw fun _ => mem_indices.1).map fun _ => le_rfl, .const _ _]
  · obtain ⟨-, rfl⟩ | ⟨-, o, ho, rfl⟩ := round_of_mem h
    · exact le_rfl
    · exact PMF.foldlM_inv (I := fun o : List T.Led × T.Log => T.reads s.2.2 ⊆ T.reads o.2) (s := ([], s.2.2))
        (fun _ hs _ _ _ h' => by exact hs.trans (reads_subset_of_mem_tryLaw h')) le_rfl o ho

variable (T 𝒪) in
/-- The vectors `per` are periods of the records `S` with the output `w`; exactly one is not orthogonal to `ŵ`. -/
structure Periods (S : T.State) (w : T.ZV) (per : Fin T.mb → Vec (Fin T.mb)) : Prop where
  indep : LinearIndependent ℝ per
  gsMax_le : maxGramSchmidtNorm per ≤ 1
  integral : ∀ x ∈ spannedLattice per, ∀ l, ∃ k : ℤ, (k : ℝ) = T.modulus l * T.width l * x l
  invariant : ∀ a a' v, ∀ x ∈ spannedLattice per, Translate T.width v x a a' → T.kernel 𝒪 a' S = T.kernel 𝒪 a S
  inner : ∃ i₀, ∀ i, inner ℝ (per i) (hat T.width w) = if i = i₀ then 1 else 0

/-- Lemma 11.7 for the vectors `F̂_l`. -/
private theorem Frame.periods {F U} (hF : T.Frame F U S.2.2) (l) :
    T.Periods 𝒪 S (F l) (Euclid.dualFamily (fun l => hat T.width (F l)) ∘ Fin.rev) := by
  have mem {c} (hc : c ∈ Submodule.span ℤ (Set.range F)) :
      hat T.width c ∈ spannedLattice fun l => hat T.width (F l) := by
    obtain ⟨z, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hc
    simp only [hat_sum, hat_smul, Int.cast_smul_eq_zsmul]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have single (l) : EuclideanSpace.single l ((T.modulus l : ℝ) * T.width l) = hat T.width
    (Pi.single l (T.modulus l)) := by
    ext l'
    by_cases e : l' = l <;> simp [hat, e]
  obtain ⟨indep, basis, gs, integral, translate⟩ := read_translate (n := n) (f := fun l => hat T.width (F l))
    (fun l => by simpa [hat] using (Rat.cast_le (K := ℝ)).2 (hF.diag l)) (fun l l' h => by simp [hat, hF.tri l l' h])
    fun l => single l ▸ mem (hF.mods l)
  rw [← basis.spannedLattice_eq] at integral translate
  refine ⟨basis.indep, gs, integral, fun a a' v x hx ht => local_runLaw _ _ S fun c hc => ?_, l.rev, fun i => ?_⟩
  · have same : a'.tor c = a.tor c := funext fun i => by
      simpa only [Input.tor_apply] using translate a a' v x hx ht c (mem (hF.reads c hc)) i
    rw [Input.read_eq, Input.read_eq, same]
  · simp [Euclid.inner_dualFamily indep, eq_comm (a := l), Fin.rev_eq_iff]

/-- P02 Lemma 11.9 (Periodicity), with `Π(𝔱) = ℛ^*`. -/
theorem exists_periods (hT : T.Valid) : ∃ per : T.State → Fin T.mb → Vec (Fin T.mb),
    ∀ a₀, ∀ S ∈ (T.kernel 𝒪 a₀).support, ∀ w, T.output S = some w → T.Periods 𝒪 S w (per S) := by
  have one (S : T.State) : ∃ per, ∀ a₀, S ∈ (T.kernel 𝒪 a₀).support → ∀ w, T.output S = some w → T.Periods 𝒪 S w
    per := by
    by_cases ex : ∃ a₀ w, S ∈ (T.kernel 𝒪 a₀).support ∧ T.output S = some w
    · obtain ⟨a₀, w, h, e⟩ := ex
      obtain ⟨complete, y, hy, rfl⟩ := of_output e
      obtain ⟨F, hF, new⟩ := (run_of_mem hT h).exists_frame hT complete le_rfl
      have periods := hF.periods (𝒪 := 𝒪) y.1
      rw [new y hy] at periods
      exact ⟨_, fun _ _ w e' => Option.some.inj (e.symm.trans e') ▸ periods⟩
    · exact ⟨0, fun a₀ h w e => (ex ⟨a₀, w, h, e⟩).elim⟩
  choose per h using one
  exact ⟨per, fun a₀ S => h S a₀⟩

end QL.P02.Tw
