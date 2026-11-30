/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Tower.Inv
import QL.P02.Tower.Periods
public import QL.Text.Alg.Law.Coupled
import QL.Comb.List.Basic
public import QL.Text.Alg.Law.Logged
import QL.Comb.List.Split

/-! # Paper 2, Algorithm 11.8: the transcript of the text, and the vectors that it determines -/

public section

namespace QL.P02.Tw

open Common Alg

/-! ## Texts with their transcripts -/

section
variable {S : Interface} {L : Laws S} {α β G : Type} {t : Alg S α} {k : α → Alg S β} {H : History S} {μ : PMF G}
  {v : G → α} {c : G → History S}

private theorem logs_bind {κ : G → PMF (β × History S)} (h : (t.logged H).Dist L (μ.map fun g => (v g, c g)))
    (h' : ∀ g ∈ μ.support, ((k (v g)).logged (c g)).Dist L (κ g)) : ((t.bind k).logged H).Dist L (μ.bind κ) := by
  intro f
  rw [logged, wp_bind, h, PMF.tsum_map_mul, PMF.tsum_bind_mul]
  exact PMF.tsum_mul_congr fun g hg => h' g hg f

/-- The rest of the text makes no call. -/
private theorem logs_map {φ : α → β} (h : (t.logged H).Dist L (μ.map fun g => (v g, c g)))
    (h' : ∀ a H, ((k a).logged H).Dist L (.pure (φ a, H))) :
    ((t.bind k).logged H).Dist L (μ.map fun g => (φ (v g), c g)) := logs_bind h fun _ _ => h' _ _

private theorem logs_pure (a : α) (H : History S) : ((Alg.pure a).logged H).Dist L (.pure (a, H)) := .pure _

private theorem logs_step [Enc α] {l} (a : α) (H : History S) : ((Alg.step l a).logged H).Dist L (.pure (a, H)) :=
  fun f => logs_pure (L := L) a H f

private theorem logs_step_bind [Enc α] {l a ν} (h : ((k a).logged H).Dist L ν) :
    (((Alg.step l a).bind k).logged H).Dist L ν := fun f => h f

private theorem logs_ask {q : S.Query} {μ : PMF (S.Answer q)} (h : (Alg.ask q).Dist L μ) :
    ((Alg.ask q).logged H).Dist L (μ.map fun a => (a, ⟨q, a⟩ :: H)) := h.map _

/-- A text whose output determines its calls. -/
private theorem logs_of_sure {μ : PMF α} {c : α → History S} (h : t.Dist L μ)
    (sure : (t.logged H).Sure L.ans fun p => p.2 = c p.1) : (t.logged H).Dist L (μ.map fun a => (a, c a)) := by
  intro f
  rw [PMF.tsum_map_mul, ← h, ← wp_logged (t := t) (L.good 0) 0 (fun a => f (a, c a)) H]
  refine le_antisymm (wp_mono (L.good 0) fun p o => ?_) (wp_mono (L.good 0) fun p o => ?_) <;> rw [← sure p o]

/-- A table each of whose entries makes one call, which the entry determines. -/
private theorem sure_logged_tab {ι : Type} [Enumeration ι] [DecidableEq ι] {ans : AllowedAnswers S} {f : ι → Alg S α}
    {c : ι → α → Σ q, S.Answer q} (h : ∀ i H, ((f i).logged H).Sure ans fun p => p.2 = c i p.1 :: H) :
    ((tab f).logged H).Sure ans fun p => p.2 = (Enumeration.list.map fun i => c i (p.1 i)).reverse ++ H := by
  have list : ((mapA Enumeration.list f).logged H).Sure ans fun p =>
      p.1.length = Enumeration.card ι ∧ p.2 = (List.zipWith c Enumeration.list p.1).reverse ++ H := by
    refine Sure.loop (fun s : (List ι × List α) × History S =>
      ∃ u, Enumeration.list = u ++ s.1.1 ∧ s.1.2.length = u.length ∧
      s.2 = (List.zipWith c u s.1.2).reverse ++ H) ⟨[], rfl, rfl, rfl⟩ ?_
    rintro ⟨⟨_ | ⟨i, l⟩, w⟩, H'⟩ ⟨u, e, len, calls⟩
    · rintro _ ⟨_, rfl, rfl⟩
      exact ⟨by simpa [Enumeration.card, e] using len, by simpa [e] using calls⟩
    · rintro _ ⟨_, ⟨_, ⟨p, o, rfl⟩, rfl⟩, rfl⟩
      exact ⟨u ++ [i], by simp [e], by simpa using len, by simp_all [h i H' p o, List.zipWith_append]⟩
  rintro _ ⟨p, o, o'⟩
  obtain ⟨len, calls⟩ := list p o
  simp only [dite_eq_left len] at o'
  obtain rfl := o'
  rw [calls]
  congr 2
  exact List.ext_getElem (by simp [len, Enumeration.card]) fun i _ _ => by simp [Enumeration.nodup.idxOf_getElem]

/-- A loop that is left early, beside a chain `κ` over all members of the list: `view u g` is what the loop holds, or
has returned, and `calls g` its transcript, when the chain is in the state `g` after the members in `u`. -/
private theorem logs_forEachUntil {ι σ : Type} {l : List ι} {f : ι → σ → Alg S (σ ⊕ α)} {κ : ι → G → PMF G}
    (view : List ι → G → σ ⊕ α) (calls : G → History S) (I : List ι → G → Prop) {g : G} {s : σ} (h₀ : I [] g)
    (start : view [] g = .inl s)
    (inv : ∀ u x v g, l = u ++ x :: v → I u g → ∀ g' ∈ (κ x g).support, I (u ++ [x]) g')
    (active : ∀ u x v g s, l = u ++ x :: v → I u g → view u g = .inl s →
      ((f x s).logged (calls g)).Dist L ((κ x g).map fun g' => (view (u ++ [x]) g', calls g')))
    (left : ∀ u x v g a, l = u ++ x :: v → I u g → view u g = .inr a →
      ∀ g' ∈ (κ x g).support, g' = g ∧ view (u ++ [x]) g = .inr a) :
    ((forEachUntil l s f).logged (calls g)).Dist L
      ((l.foldlM (fun g x => κ x g) g).map fun g => (view l g, calls g)) := by
  intro F
  let E := L.fn 0
  have nil (s H) : ((forEachUntil [] s f).logged H).wp E 0 F = F (.inl s, H) :=
    (wp_loop_eq (L.good 0) ..).trans (zero_add _)
  have cons (x v s H) : ((forEachUntil (x :: v) s f).logged H).wp E 0 F = ((f x s).logged H).wp E 0 fun p =>
      p.1.elim (fun s => ((forEachUntil v s f).logged p.2).wp E 0 F) fun a => F (.inr a, p.2) := by
    refine (wp_loop_eq (L.good 0) ..).trans ((zero_add _).trans (congrArg (((f x s).logged H).wp E 0) ?_))
    funext ⟨o, H'⟩
    cases o <;> rfl
  suffices rest : ∀ v u g, l = u ++ v → I u g →
      (view u g).elim (fun s => ((forEachUntil v s f).logged (calls g)).wp E 0 F) (fun a => F (.inr a, calls g)) =
        ∑' g', v.foldlM (fun g x => κ x g) g g' * F (view l g', calls g') by
    rw [PMF.tsum_map_mul, ← rest l [] g rfl h₀, start, Sum.elim_inl]
  intro v
  induction v with
  | nil =>
    rintro u g e -
    rw [List.foldlM_nil, e, List.append_nil]
    refine Eq.trans ?_ (PMF.tsum_pure_mul g fun g => F (view u g, calls g)).symm
    cases view u g <;> simp [nil]
  | cons x v ih =>
    intro u g e hg
    have later (g') (h : g' ∈ (κ x g).support) := ih (u ++ [x]) g' (by simp [e]) (inv u x v g e hg g' h)
    rw [PMF.foldlM_cons, PMF.tsum_bind_mul, ← PMF.tsum_mul_congr later]
    cases hv : view u g with
    | inl s => rw [Sum.elim_inl, cons, active u x v g s e hg hv, PMF.tsum_map_mul]
    | inr a =>
      refine ((PMF.tsum_mul_congr fun g' h => ?_).trans (PMF.tsum_mul_const ..)).symm
      obtain ⟨rfl, returned⟩ := left u x v g a e hg hv g' h
      rw [returned]
      rfl

end

/-! ## The calls that the records stand for -/

variable {n m q : ℕ} (T : Tw n m q)

/-- The choice of `x.2` among `x.1` numbers. -/
private def picked (n m q : ℕ) (x : ℕ × ℕ) : Σ c, (SisIdeal n m q).Answer c := ⟨.inl (.inl x.1), x.2⟩

/-- The choice that gives the entry `u` of `φ`. -/
private def entryPick (unit : Bool) (u : ZMod q) : ℕ × ℕ :=
  if unit then ((units q).length, (units q).idxOf u.val) else (q, u.val)

/-- The choices that give the signs, the last one first. -/
private def signPicks (ς : Fin m → Bool) : List (ℕ × ℕ) := ((List.finRange m).map fun t => (2, (ς t).toNat)).reverse

/-- The choices that give the pair `(i₀, φ)`. -/
private def pairPicks (x : Fin m × (Fin m → ZMod q)) : List (ℕ × ℕ) :=
  ((List.finRange m).map fun t => entryPick (t = x.1) (x.2 t)).reverse ++ [(m, x.1.1)]

/-- The calls of an iteration. -/
private def entryCalls (e : T.Entry) : History (SisIdeal n m q) :=
  ⟨.inr e.query, e.answer⟩ :: (pairPicks e.pair ++ signPicks e.signs).map (picked n m q)

/-- The calls of the iterations of an attempt. -/
private def attCalls (s : T.Att) : History (SisIdeal n m q) := s.2.2.flatMap (entryCalls T)

/-- The calls of all attempts. -/
private noncomputable def logCalls (log : T.Log) : History (SisIdeal n m q) :=
  log.flatMap fun x => attCalls T x.2.2 ++ [picked n m q (T.μ, x.2.1)]

variable {T} [NeZero m] [NeZero q] {𝒪 : SisOrc n m q} {P : List T.Led} {β k j τ : ℕ} {s : T.Att} {log : T.Log}
  {a : Input n T.modulus} {l : Fin T.mb} {H : History (SisIdeal n m q)}

omit [NeZero m] [NeZero q] in
private theorem attCalls_next (τ y e) : attCalls T (T.next τ y s e) = entryCalls T e ++ attCalls T s := by
  rw [attCalls, next_log, List.flatMap_cons, attCalls]

omit [NeZero m] [NeZero q] in
private theorem sure_logged_pick {r : ℕ} (pos : 1 ≤ r) (H : History (SisIdeal n m q)) :
    ((pick r).logged H).Sure (idealLaws n 𝒪).ans fun p => p.1 < r ∧ p.2 = picked n m q (r, p.1) :: H := by
  rintro _ ⟨u, ⟨_, rfl, hu⟩, rfl⟩
  exact ⟨(mem_support_uniformBelow pos).1 hu, rfl⟩

omit [NeZero m] [NeZero q] in
private theorem logs_signText : ((signText n m q).logged H).Dist (idealLaws n 𝒪)
    ((uniformLaw _).map fun ς => (ς, (signPicks ς).map (picked n m q) ++ H)) := by
  refine logs_of_sure dist_signText ?_
  rintro _ ⟨⟨w, H'⟩, o, _, ⟨_, -, rfl⟩, rfl⟩
  have bit (u : ℕ) (lt : u < 2) : (decide (u = 1)).toNat = u := by interval_cases u <;> rfl
  have calls := sure_logged_tab (c := fun _ u => picked n m q (2, (decide (u = 1)).toNat))
    (fun _ H p o => by simpa [bit _ (sure_logged_pick one_le_two H p o).1] using (sure_logged_pick one_le_two H p o).2)
    _ o
  simpa [signPicks, Enumeration.list, Function.comp_def] using calls

omit [NeZero m] in
private theorem sure_logged_entryText (unit : Bool) (H : History (SisIdeal n m q)) :
    ((entryText n m q (units q) unit).logged H).Sure (idealLaws n 𝒪).ans fun p =>
      p.2 = picked n m q (entryPick unit p.1) :: H := by
  rintro _ ⟨p, o, rfl⟩
  cases unit
  · obtain ⟨lt, calls⟩ := sure_logged_pick (NeZero.pos q) H _ o
    simp [entryPick, ZMod.val_cast_of_lt lt, calls]
  · obtain ⟨lt, calls⟩ := sure_logged_pick length_units_pos H _ o
    have nodup : (units q).Nodup := List.nodup_range.filter _
    simp [entryPick, lt, ZMod.val_cast_of_lt (mem_units.1 (List.getElem_mem lt)).1, nodup.idxOf_getElem, calls]

private theorem logs_pairText : ((pairText n m q (units q)).logged H).Dist (idealLaws n 𝒪)
    ((pairLaw m q).map fun x => (x, (pairPicks x).map (picked n m q) ++ H)) := by
  refine logs_of_sure dist_pairText ?_
  rintro _ ⟨i, o₁, φ, o₂, _, ⟨_, -, rfl⟩, rfl⟩
  obtain ⟨lt, position⟩ := sure_logged_pick (NeZero.pos m) H _ o₁
  have entries := sure_logged_tab (c := fun t u => picked n m q (entryPick (t = Fin.ofNat m i.1) u))
    (fun _ => sure_logged_entryText _) _ o₂
  simpa [pairPicks, Enumeration.list, Function.comp_def, Nat.mod_eq_of_lt lt, position] using entries

/-! ## The output and the transcript of the text -/

variable (T) in
/-- The vector `w` of the attempt for `l`, if `i` stages have succeeded. -/
private noncomputable def held (j : ℕ) (l : Fin T.mb) (i : ℕ) (s : T.Att) : Option T.ZV :=
  if s.1 = i then some (T.start j l + s.2.1) else none

private theorem logs_iteration (y) :
    ((T.iteration (units q) a τ (T.start j l + s.2.1) y).logged (attCalls T s ++ H)).Dist (idealLaws n 𝒪)
      ((T.iterLaw 𝒪 (a.read q ∘ T.lift j l) τ y s).map fun s' => (held T j l (s.1 + 1) s', attCalls T s' ++ H)) := by
  refine (logs_bind logs_signText fun ς _ => logs_bind logs_pairText fun x _ =>
    logs_step_bind (logs_map (logs_ask (dist_consult _)) fun _ => logs_step _)).congr ?_
  simp only [iterLaw, PMF.map_bind, PMF.map_comp]
  refine congrArg _ (funext fun ς => congrArg _ (funext fun x => ?_))
  rw [inst_syms]
  congr 1 with o : 1
  refine Prod.ext ?_ (by simp [attCalls_next, entryCalls])
  simp only [Function.comp, next]
  cases o.filter _ <;> simp [held, add_assoc]

private theorem logs_stageText (hT : T.Valid) (stage : s.1 + 1 = τ) :
    ((T.stageText (units q) a (T.vectors P) β τ (T.start j l + s.2.1)).logged (attCalls T s ++ H)).Dist (idealLaws n 𝒪)
      (((T.positions τ).foldlM (fun s i => T.stepLaw 𝒪 (a.read q ∘ T.lift j l) P β i s) s).map fun s' =>
        (held T j l τ s', attCalls T s' ++ H)) := by
  have current {u i v} (e : T.positions τ = u ++ i :: v) : T.stage i = τ :=
    hT.stage_of_mem_positions (by omega) (e ▸ by simp)
  refine (logs_map (logs_forEachUntil (κ := T.stepLaw 𝒪 (a.read q ∘ T.lift j l) P β)
    (fun _ g => (held T j l τ g).elim (.inl ()) .inr) (attCalls T · ++ H)
    (fun _ g => g.1 = τ ∨ g.1 + 1 = τ ∧ g.2.1 = s.2.1) (.inr ⟨stage, rfl⟩) (by simp [held, ← stage])
    (fun u i v g e hg g' h => ?_) (fun u i v g _ e hg pending => ?_) fun u i v g w e hg done g' h => ?_)
    fun _ => logs_pure _).congr ?_
  · obtain rfl | ⟨active, ς, x, o, -, rfl⟩ := step_of_mem h
    · exact hg
    · rcases next_cases _ _ g _ with e' | ⟨_, -, -, e'⟩ <;> rw [e'] <;> grind [current e]
  · obtain ⟨active, same⟩ : g.1 + 1 = τ ∧ g.2.1 = s.2.1 := hg.resolve_left fun e => by simp [held, e] at pending
    rw [stepLaw, current e, ite_eq_left active, ← same, ← active]
    exact logs_map (logs_step_bind (logs_iteration _)) fun _ => logs_pure _
  · have idle : g.1 + 1 ≠ T.stage i := fun active => by simp [held, ← current e, ← active] at done
    exact ⟨by simpa [stepLaw, idle] using h, done⟩
  · congr 1 with g : 1
    cases held T j l τ g <;> rfl

private theorem foldlM_flatMap {ι κ σ : Type} (l : List ι) (f : ι → List κ) (g : σ → κ → PMF σ) (s : σ) :
    (l.flatMap f).foldlM g s = l.foldlM (fun s x => (f x).foldlM g s) s := by
  induction l generalizing s <;> simp only [List.flatMap_nil, List.flatMap_cons, pmf, *]

open Classical in
private theorem logs_attempt (hT : T.Valid) : ((T.attempt (units q) a (T.vectors P) j l).logged H).Dist (idealLaws n 𝒪)
    ((T.attLaw 𝒪 (a.read q ∘ T.lift j l) P).map fun o =>
      (if T.Wins j o.2 then some (T.start j l + o.2.2.1) else none,
        attCalls T o.2 ++ picked n m q (T.μ, o.1) :: H)) := by
  rw [attLaw, PMF.map_bind]
  refine logs_bind (logs_ask (dist_pick _)) fun β _ => logs_step_bind <| (logs_map (logs_forEachUntil
    (κ := fun τ => (T.positions τ).foldlM fun s i => T.stepLaw 𝒪 (a.read q ∘ T.lift j l) P β i s)
    (fun u g => (held T j l u.length g).elim (.inr ()) .inl) (attCalls T · ++ picked n m q (T.μ, β) :: H)
    (fun u g => g.1 ≤ u.length) (g := (0, 0, [])) le_rfl (by simp [held]) (fun u τ v g e hg => ?_)
    (fun u τ v g w e _ reached => ?_) fun u τ v g _ e hg failed g' h => ?_) fun _ => logs_step _).congr ?_
  · obtain ⟨rfl, -⟩ := List.range'_eq_append_cons e
    refine PMF.foldlM_inv (fun s hs i hi s' h => ?_) (by simp; omega)
    obtain rfl | ⟨active, ς, x, o, -, rfl⟩ := step_of_mem h
    · exact hs
    · rw [hT.stage_of_mem_positions (by omega) hi] at active
      rcases next_cases _ _ s _ with e' | ⟨_, -, -, e'⟩ <;> rw [e'] <;> grind
  · obtain ⟨rfl, -⟩ := List.range'_eq_append_cons e
    obtain ⟨stages, rfl⟩ : g.1 = u.length ∧ T.start j l + g.2.1 = w := by grind [held]
    rw [List.length_append, List.length_singleton, add_comm u.length]
    exact logs_step_bind (logs_map (logs_stageText hT (by omega)) fun _ => logs_pure _)
  · obtain ⟨rfl, -⟩ := List.range'_eq_append_cons e
    have behind : g.1 < u.length := hg.lt_of_ne fun e => by simp [held, e] at failed
    refine ⟨PMF.foldlM_inv (I := (· = g)) ?_ rfl g' h, by simp [held, (behind.trans (Nat.lt_succ_self _)).ne]⟩
    rintro _ rfl i hi s' h
    simpa [stepLaw, hT.stage_of_mem_positions (by omega) hi, add_comm 1, behind.ne] using h
  · rw [batchLaw, hT.range_a, foldlM_flatMap, PMF.map_comp]
    congr 1 with g : 1
    by_cases all : g.1 = T.d <;> simp [held, Wins, all, Option.filter]

private theorem logs_levelText (hT : T.Valid) :
    ((T.levelText (units q) a (T.vectors P) j).logged (logCalls T log)).Dist (idealLaws n 𝒪)
      ((T.levelLaw 𝒪 (a.read q) P j log (T.indices j)).map fun o =>
        (if o.1.length = T.target j then some (T.vectors o.1) else none, logCalls T o.2)) := by
  refine (logs_map (logs_forEachUntil (κ := T.tryLaw 𝒪 (a.read q) P j)
    (fun _ g => if g.1.length = T.target j then .inr (T.vectors g.1) else .inl (T.vectors g.1)) (logCalls T ·.2)
    (fun _ g => g.1.length ≤ T.target j) (g := ([], log)) (Nat.zero_le _) (by simp [hT.target_pos.ne])
    (fun u l v g _ hg g' h => ?_) (fun u l v g Q _ hg needed => ?_) fun u l v g Q _ _ full g' h => ?_)
    fun _ => logs_pure _).congr ?_
  · obtain ⟨-, rfl⟩ | ⟨lt, o, -, rfl⟩ := try_of_mem h
    · exact hg
    · rcases fst_record l g o with e | ⟨-, e⟩ <;> rw [e]
      exacts [hg, by simpa using lt]
  · obtain ⟨ne, rfl⟩ : g.1.length ≠ T.target j ∧ T.vectors g.1 = Q := by grind
    refine logs_step_bind ((logs_map (logs_attempt hT) fun _ => logs_pure _).congr ?_)
    rw [tryLaw, ite_eq_left (hg.lt_of_ne ne), PMF.map_comp]
    congr 1 with o : 1
    by_cases win : T.Wins j o.2 <;> simp [record, result, win, logCalls]
  · obtain ⟨-, rfl⟩ | ⟨lt, -⟩ := try_of_mem h
    exacts [⟨rfl, full⟩, by simp [lt.ne] at full]
  · congr 1 with g : 1
    simp [apply_ite Sum.getRight?]

private theorem logs_text (hT : T.Valid) (a) : ((T.text (units q) a).logged []).Dist (idealLaws n 𝒪)
    ((T.kernel 𝒪 a).map fun S => (T.output S, logCalls T S.2.2)) := by
  refine logs_step_bind ((logs_map (logs_forEachUntil (κ := T.roundLaw 𝒪 (a.read q))
    (fun u S => if S.1 = u.length then .inl (T.vectors S.2.1) else .inr ()) (logCalls T ·.2.2)
    (fun u S => S.1 ≤ u.length) (g := (0, T.first, [])) le_rfl (by simp [first]) (fun u j v S e hS S' h => ?_)
    (fun u j v S Q e _ complete => ?_) fun u j v S _ e hS failed S' h => ?_) fun _ => logs_step _).congr ?_)
  · obtain ⟨rfl, -⟩ := List.range'_eq_append_cons e
    obtain ⟨-, rfl⟩ | ⟨-, o, -, rfl⟩ := round_of_mem h <;> grind [close]
  · obtain ⟨rfl, -⟩ := List.range'_eq_append_cons e
    obtain ⟨level, rfl⟩ : S.1 = u.length ∧ T.vectors S.2.1 = Q := by grind
    refine logs_step_bind ((logs_map (logs_levelText hT) fun _ => logs_pure _).congr ?_)
    rw [roundLaw, ite_eq_left (by omega), PMF.map_comp]
    congr 1 with o : 1
    by_cases full : o.1.length = T.target (1 + u.length) <;> simp [close, full, add_comm u.length]
  · obtain ⟨rfl, -⟩ := List.range'_eq_append_cons e
    obtain ⟨-, rfl⟩ | ⟨run, -⟩ := round_of_mem h <;> grind
  · congr 1 with S : 1
    by_cases complete : S.1 = T.js + 1 <;> simp [output, complete]

/-! ## The transcript determines the vectors -/

section
variable {A σ C : Type} {K : A → PMF σ} {tr : σ → List C} {s : σ}

/-- The transcripts `tr` of the outcomes extend `start`, and outcomes whose transcripts begin the same list (from its
end) are equal. -/
private def Determined (K : A → PMF σ) (tr : σ → List C) (start : List C) : Prop :=
  ∀ a, ∀ s ∈ (K a).support, start <:+ tr s ∧ ∀ a', ∀ s' ∈ (K a').support, ∀ z, tr s <:+ z → tr s' <:+ z → s = s'

private theorem Determined.ite {c : Prop} [Decidable c] (h : Determined K tr (tr s)) :
    Determined (fun a => if c then K a else .pure s) tr (tr s) := by
  split_ifs
  exacts [h, by simp +contextual [Determined]]

private theorem Determined.foldlM {ι : Type} {κ : A → σ → ι → PMF σ} (h : ∀ s i, Determined (κ · s i) tr (tr s))
    (l : List ι) (s : σ) : Determined (fun a => l.foldlM (κ a) s) tr (tr s) := by
  induction l generalizing s with
  | nil => simp +contextual [Determined, Pure.pure]
  | cons i l ih =>
    simp only [Determined, PMF.foldlM_cons, PMF.mem_support_bind_iff]
    rintro a s₁ ⟨u, hu, h₁⟩
    refine ⟨(h s i a u hu).1.trans (ih u a s₁ h₁).1, ?_⟩
    rintro a' s₂ ⟨u', hu', h₂⟩ z hz hz'
    obtain rfl := (h s i a u hu).2 a' u' hu' z ((ih u a s₁ h₁).1.trans hz) ((ih u' a' s₂ h₂).1.trans hz')
    exact (ih u a s₁ h₁).2 a' s₂ h₂ z hz hz'

private theorem eq_of_suffix {u v z : List C} (hu : u <:+ z) (hv : v <:+ z) (len : u.length = v.length) : u = v :=
  (List.suffix_of_suffix_length_le hu hv len.le).eq_of_length len

end

omit [NeZero m] [NeZero q] in
private theorem picked_injective : (picked n m q).Injective := by
  rintro ⟨_, _⟩ ⟨_, _⟩ ⟨⟩
  rfl

omit [NeZero m] in
/-- The uniform choices of an iteration determine the signs and the pair. -/
private theorem eq_of_picks_eq {ς ς' : Fin m → Bool} {x x' : Fin m × (Fin m → ZMod q)} (hx : IsUnit (x.2 x.1))
    (e : pairPicks x ++ signPicks ς = pairPicks x' ++ signPicks ς') : ς = ς' ∧ x = x' := by
  obtain ⟨pair, signs⟩ := List.append_inj e (by simp [pairPicks])
  unfold pairPicks at pair
  obtain ⟨entries, position⟩ := List.append_inj pair (by simp)
  have same : x.1 = x'.1 := Fin.ext (by simpa using position)
  rw [List.reverse_inj, List.map_eq_map_iff] at entries
  rw [signPicks, signPicks, List.reverse_inj, List.map_eq_map_iff] at signs
  have sign (t) : ς t = ς' t := by
    have bit := signs t (List.mem_finRange t)
    cases e : ς t <;> cases e' : ς' t <;> simp_all
  refine ⟨funext sign, Prod.ext same (funext fun t => ZMod.val_injective q ?_)⟩
  have entry := entries t (List.mem_finRange t)
  obtain rfl | ne := eq_or_ne t x.1
  · have mem : (x.2 x.1).val ∈ units q := mem_units.2 ⟨ZMod.val_lt _, by simpa using hx⟩
    simpa [entryPick, ← same, List.idxOf_inj mem] using entry
  · simpa [entryPick, ← same, ne] using entry

private theorem determined_batchLaw : Determined (T.batchLaw 𝒪 · P β k) (attCalls T · ++ H) H := by
  refine .foldlM (tr := (attCalls T · ++ H)) (fun s i => .ite ?_) _ (0, 0, [])
  simp only [Determined, iterLaw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  rintro _ _ ⟨ς, -, x, hx, o, -, rfl⟩
  refine ⟨by simp [attCalls_next, List.suffix_append], ?_⟩
  rintro _ _ ⟨ς', -, x', -, o', -, rfl⟩ z hz hz'
  have same := eq_of_suffix hz hz' (by simp [attCalls_next, entryCalls, pairPicks, signPicks])
  simp only [attCalls_next, entryCalls, List.append_left_inj, List.cons.injEq] at same
  obtain ⟨rfl, rfl⟩ := eq_of_picks_eq (mem_support_pairLaw.1 hx) (picked_injective.list_map same.2)
  obtain ⟨query, answer⟩ := Sigma.mk.inj same.1
  rw [Sum.inr.inj query, eq_of_heq answer]

private theorem determined_levelLaw {L} : Determined (T.levelLaw 𝒪 · P j log L) (logCalls T ·.2) (logCalls T log) := by
  refine .foldlM (tr := fun s : List T.Led × T.Log => logCalls T s.2) (fun s l => .ite ?_) _ ([], log)
  simp only [Determined, attLaw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  have calls (o) : logCalls T (T.record j l s o).2 = attCalls T o.2 ++ picked n m q (T.μ, o.1) :: logCalls T s.2 := by
    simp [record, logCalls]
  rintro _ _ ⟨_, ⟨β, -, s₁, h₁, rfl⟩, rfl⟩
  refine ⟨calls _ ▸ (List.suffix_cons ..).trans (List.suffix_append ..), ?_⟩
  rintro _ _ ⟨_, ⟨β', -, s₂, h₂, rfl⟩, rfl⟩ z hz hz'
  rw [calls] at hz hz'
  have batch := eq_of_suffix ((List.suffix_append ..).trans hz) ((List.suffix_append ..).trans hz') rfl
  obtain rfl : β = β' := (Prod.mk.inj (picked_injective (List.cons.inj batch).1)).2
  rw [(determined_batchLaw _ s₁ h₁).2 _ s₂ h₂ z hz hz']

/-- P02, proof of Lemma 11.9: the vectors of all iterations are determined by the transcript. -/
private theorem determined_runLaw : Determined (T.runLaw 𝒪 · k) (logCalls T ·.2.2) [] := by
  refine .foldlM (tr := fun S : T.State => logCalls T S.2.2) (fun S j => .ite ?_) _ (0, T.first, [])
  simp only [Determined, PMF.mem_support_map_iff]
  rintro ev _ ⟨o, ho, rfl⟩
  refine ⟨(determined_levelLaw ev o ho).1, ?_⟩
  rintro ev' _ ⟨o', ho', rfl⟩ z hz hz'
  rw [(determined_levelLaw ev o ho).2 ev' o' ho' z hz hz']

/-- The transcript of the text is a function `calls` of the records, from which the records are recovered. -/
theorem exists_calls (hT : T.Valid) : ∃ (calls : T.State → History (SisIdeal n m q)) (back : _ → T.State), ∀ a,
    ((T.text (units q) a).logged []).Dist (idealLaws n 𝒪) ((T.kernel 𝒪 a).map fun S => (T.output S, calls S)) ∧
      ∀ S ∈ (T.kernel 𝒪 a).support, back (calls S) = S := by
  have inj : Set.InjOn (fun S : T.State => logCalls T S.2.2) {S | ∃ a, S ∈ (T.kernel 𝒪 a).support} :=
    fun S ⟨_, h⟩ S' ⟨_, h'⟩ e => (determined_runLaw _ S h).2 _ S' h' _ List.suffix_rfl (e ▸ List.suffix_rfl)
  exact ⟨_, _, fun a => ⟨logs_text hT a, fun S hS => inj.leftInvOn_invFunOn ⟨a, hS⟩⟩⟩

end QL.P02.Tw
