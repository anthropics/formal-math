/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Texts.Calls.Does
public import QL.P02.QFinite.SampleState
public import QLStatement.P02.Text.Three.Algorithms
import QL.Quantum.Uniform.Template.Flat
import QL.Algo.Lattice.Basis.ListsPoly
import QL.P02.Q.Step
import QL.Num.Logs.Basic
public import QL.P02.Q.Prep

/-! # Paper 2, Appendix B.1: the finite-precision version of QSample -/

public section

namespace QL.P02

open Euclid Module Real Matrix Alg Crypto Crypto.Quantum Ket
open scoped Kronecker

attribute [local instance] Turns.machine

variable {Γ : Ctx} {d n l w : Γ.ι → ℕ} {B : ∀ i, List (QVec (d i))}

/-- Templates apply the operators that approximate the rotations and phase shifts. -/
class Turns.Built [HMode] [Phase] [Among] [Turns] : Prop where
  some : ∃ E, Among.ok E
  circuits : ∃ _ : Extra, Turns.Uniform ∧ Extra.Hosted

/-- The methods of the programs, with the circuits at hand for the rotations and phase shifts. -/
noncomputable instance Prep.angles [τ : Turns] : Prep.Angles := { Prep.series, τ with }

instance [HMode] : @Turns.Built _ .all .any .machine :=
  ⟨⟨.trivial, trivial⟩, .none, inferInstance, inferInstance⟩

private theorem poly_cent {k l : Γ.ι → ℕ} {c : ∀ i, Coset (k i) (l i)} (hk : PolyU Γ k) (hl : PolyU Γ l)
    (hc : Poly Γ c) :
    Poly Γ fun i => QS.centeredCoset (c i) :=
  have h := (hc.weaken.app (Poly.var (Γ := Γ) (P := fun _ _ => True))).zmod_val
  .lam (.fin hk) (.ite' (((Poly.const 2).nat_mul h).nat_lt ((Poly.const 2).nat_pow hl.weaken)) h.int_natCast
    (h.int_natCast.int_sub ((Poly.const 2).int_pow hl.weaken)))

/-- Steps 2 and 3 as a template with two calls; the coset in the input register is read. -/
private theorem hcalls_steps [HMode] [Phase] [Among] [Turns] [Extra] [Turns.Uniform] [Extra.Hosted] {Q : QCtx}
    {k l W w p d : Q.par.ι → ℕ} (hk : PolyU Q.par k) (hl : PolyU Q.par l) (hW : PolyU Q.par W) (hw : PolyU Q.par w)
    (hp : PolyU Q.par p) (hd : PolyU Q.par d) {x : ∀ j, Coefficients (k (Q.π j))} (hx : Poly Q.all x)
    {X : ∀ j, Staged (Coset (k (Q.π j)) (W (Q.π j)) × Dial (d (Q.π j))) _} (hX : QStg Q False ⊤ ⊤ X) :
    HCalls Q (fun i => k i * l i) (fun i => k i * w i) (fun _ => 1) (fun _ => 2) (fun _ => 1)
      (Y := fun j => Coset (k (Q.π j)) (l (Q.π j))) ⊤ fun 𝓑 j => ⟨_, (QS.steps (l := l (Q.π j)) (w := w (Q.π j)) (x j)
        (𝓑.socket _ _) (X j) (p (Q.π j))).circuit, fun t => t.1.1.1⟩ := by
  have hQ := hX.ok
  have k' := hQ.poly hk
  have pow {n} (hn : PolyU Q.par n) := (Poly.const 2).nat_pow (hQ.poly hn)
  let R j := QS.Regs (k (Q.π j)) (l (Q.π j)) (W (Q.π j)) (Dial (d (Q.π j)))
  let O j := Fin (k (Q.π j) * w (Q.π j)) → Bool
  have further := reg_further hQ
  have rR : Q.Reg R := by staged [R]
  have rO : Q.Reg O := by staged [O]
  have blank : Poly Q.all fun _ => (0 : Further) := poly_further_zero
  have fresh : Poly Q.all fun j => (0 : Coset (k (Q.π j)) (W (Q.π j)) × Dial (d (Q.π j))) :=
    (Poly.pi_zero (.fin k') (pow hW).zmod_zero).mk ((Poly.pi_zero (.fin (hQ.poly hd)) (.const 0)).mk blank)
  have shift := (pow hl).red hx
  have found : Poly (Q.on fun j => R j × O j) fun p => residueOf (2 ^ W (Q.π p.1)) (coefOf _ _ p.2.1.2 - x p.1) :=
    (pow hW).weaken.red ((poly_coefOf k'.weaken (hQ.poly hw).weaken Poly.var.snd).pi_sub hx.weaken
      (Poly.var.fst.int_sub Poly.var.snd))
  have add := QStg.injection (A := R) (f := fun j => QS.shift (x j)) (fun j => QS.restore (x j))
    (by simp [QS.shift, QS.restore]) (by poly [QS.shift]) (by poly [QS.restore])
  have restore := QStg.injection (A := R) (f := fun j => QS.restore (x j)) (fun j => QS.shift (x j))
    (by simp [QS.shift, QS.restore]) (by poly [QS.restore]) (by poly [QS.shift])
  have prepare : QStg Q False ⊤ ⊤ fun j => QS.prepare (l := l (Q.π j)) (w := w (Q.π j)) (x j) (X j) :=
    (QStg.injection (fun _ _ => ()) (fun _ _ => rfl) fresh.weaken).seq (hX.seq (.seq (.writes
      (.injection (fun _ => Prod.snd) (fun _ _ => rfl)
        (((pow hl).weaken.red (poly_cent k'.weaken (hQ.poly hW).weaken Poly.var.fst)).mk Poly.var))
      [false] fun _ _ _ => rfl) (.seq (.writes add [false] fun _ _ _ => rfl) (.injection fun _ => Prod.fst))))
  have addBeside := QStg.injection (A := fun j => R j × O j) (f := fun j => Prod.map (QS.shift (x j)) id)
    (fun j => Prod.map (QS.restore (x j)) id) (by simp [QS.shift, QS.restore]) (by poly [QS.shift, Prod.map])
    (by poly [QS.restore, Prod.map])
  have restoreBeside := QStg.injection (A := fun j => R j × O j) (f := fun j => Prod.map (QS.restore (x j)) id)
    (fun j => Prod.map (QS.shift (x j)) id) (by simp [QS.shift, QS.restore]) (by poly [QS.restore, Prod.map])
    (by poly [QS.shift, Prod.map])
  have sub := QStg.injection (A := fun j => R j × O j) (f := fun j p => (QS.sub (x j) p.1 p.2, p.2))
    (fun j p => ((p.1.1, p.1.2.1 + residueOf _ (coefOf _ _ p.2 - x j), p.1.2.2), p.2)) (by simp [QS.sub])
      (by poly [QS.sub])
  have between : QStg Q False ⊤ ⊤ fun j =>
      QS.between (l := l (Q.π j)) (W := W (Q.π j)) (w := w (Q.π j)) (N := Dial (d (Q.π j))) (x j) :=
    .tidy <| .seq (.writes restoreBeside [false, false] fun _ _ _ => rfl)
      (.seq (.writesCopy sub Poly.var.fst.snd.fst) (.writes addBeside [false, false] fun _ _ _ => rfl))
  have transform : QStg Q False ⊤ ⊤ fun j =>
      QS.transform (W := W (Q.π j)) (l := l (Q.π j)) (N := Dial (d (Q.π j))) (x j) (p (Q.π j)) :=
    .seq (.writes restore [false] fun _ _ _ => rfl)
      (.before_all (.seq (.injection (fun _ => Prod.fst) (hf := Poly.var.mk blank.weaken))
        (stg_fourier hQ hp hk hl).oneWay) hX.src.small)
  have whole := HCalls.erasing (inp := fun _ r => vecBits _ r.1) (out := fun _ t => t.1.1) (hk.un_mul hl) (hk.un_mul hw)
    (.of_small rR) (.small prepare (.un_const 1)) (poly_vecBits k'.weaken (hQ.poly hl).weaken Poly.var.fst)
    (.small between (.un_const 1)) (.small (transform.before_all rO).fromClean (.un_const 1)) (by staged)
    Poly.var.fst.fst (by staged)
  exact whole.mono (N' := fun _ => 1) (.const 9) (fun _ => by decide) fun _ => le_rfl

private theorem Fine.wide {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k l n : ℕ} {b : Fin k → F} {r : ℝ}
    (fine : Fine b l n r) (hr : 0 < r) (c) : √n * ‖dualFamily b c‖ ≤ 1 / (2 * r) * 2 ^ l := by
  obtain ⟨eq, le⟩ := fine.le_tau_mul hr c
  linarith [show 0 ≤ √n * ‖dualFamily b c‖ by positivity]

/-- The shift `x₀` has a positive squared width `s₂² = s² - τ²`, at which it can be drawn with the basis `R⁻¹ b_j^*`. -/
private theorem gridWide_shift {d l n : ℕ} {B : List (QVec d)} {sq rq : ℚ} (rank : B.length ≤ n)
    (n8 : 8 ≤ n) (pos : 0 < sq) (le : 1 / sq ≤ rq) (grid : Fine (fam B) l n √(1 / sq : ℚ)) :
    GridWide B l (sq - 1 / (4 * rq)) := by
  have r0 : 0 < rq := (one_div_pos.2 pos).trans_le le
  have quarter_le : sq / 4 ≤ sq - 1 / (4 * rq) := by logs
  have width_pos : 0 < sq - 1 / (4 * rq) := lt_of_lt_of_le (by positivity) quarter_le
  refine ⟨width_pos, fun c => ?_⟩
  have root_le : √(log (2 * B.length + 4) / π) ≤ √n := sqrt_le_sqrt (by logs)
  have s_pos : 0 < √(sq : ℝ) := sqrt_pos.2 (mod_cast pos)
  have inv_eq : 1 / √(sq : ℝ) = √((1 / sq : ℚ) : ℝ) := by simp
  have short := grid.norm_grid_le (by omega) s_pos inv_eq.le (sqrt_le_sqrt (Rat.cast_le.2 le)) c
  have width : √(sq : ℝ) ^ 2 - (1 / (2 * √(rq : ℝ))) ^ 2 = ((sq - 1 / (4 * rq) : ℚ) : ℝ) := by logs
  rw [width, norm_smul, norm_inv, norm_pow, Real.norm_ofNat, le_div_iff₀ (by positivity), mul_assoc,
    inv_mul_le_iff₀ (by positivity)] at short
  grw [root_le, ← short]
  gcongr
  exact le_mul_of_one_le_left (sqrt_nonneg _) one_le_two

theorem serves_single {a o : ℕ} {α : Type} {J : HJob} {out : List Bool → α} {𝓑 R} [HMode] [Phase] (wf : J.WF a o)
    (h : J.Tries 𝓑 a o out R) : (⟨fun _ => J, fun _ => out⟩ : Server (single R).S).Serves a o 𝓑 (single R).circuit
      (single R).text (J.run out) :=
  Server.Serves.ask (V := ⟨fun _ => J, fun _ => out⟩) (R := (single R).circuit) (q := ()) ⟨wf, h⟩

/-- The errors of steps 2 and 3: the prepared vector `ψ` is within `δ` of the Gaussian state, and the approximations of
the rotations and phase shifts contribute `2^(-p)`. -/
private theorem tv_steps_le [Turns] {d n l w w₀ W p : ℕ} {B : List (QVec d)} {τq : ℚ} {δ : ℝ}
    (β : HBox (B.length * l) (B.length * w)) (x : Coefficients B.length) (h₀ : w₀ < W) (hw : w < W) :
    let e := p + Nat.clog 2 (turnCount B n l τq p)
    let ψ := prepAmp B n l τq p
    (prepOp B n l τq W p e).Good ((∑ c, Prep.depth n (τq / gsSq (fineGram B l) c) : ℕ) *
      ((prepDigits B n l τq p + 5 : ℕ) * Turns.rotError e)) → (∀ y, ψ y ≠ 0 → ∀ c, 2 * |y c| < 2 ^ w₀) →
    (∀ c, ((prepOp B n l τq W p e).ideal *ᵥ ket 0) c = ψ (QS.centeredCoset c)) → HasSum (fun y => ‖ψ y‖ ^ 2) 1 →
    √(∑' y, ‖ψ y - squareRootState (gridGaussian (fam B) l √τq) y‖ ^ 2) ≤ δ →
      ∀ ν, Caller.HasLaw ⟨_, (QS.steps (l := l) (w := w) x
      ((Plug.single β).socket _ _) (gaussianState B n l τq W p e) e).circuit, fun t => t.1.1.1⟩ β.adv ν →
    (ν.map QS.centeredCoset).totalVariation ((boxDecoder β).measured (squareRootState (gridGaussian (fam B) l √τq)) x) ≤
      δ + 2⁻¹ ^ p := by
  intro e ψ good supp amp unit near ν law
  obtain ⟨z, hz, -, state⟩ := mat_gaussianState B n l τq W p e
  obtain ⟨z', hz', transform⟩ := mat_fourierBy (k := B.length) (l := l) e
  have fourier := (good_fourierOp (k := B.length) (l := l) e).op
  have phased := law.unique
    (QS.hasLaw_steps x β (state ▸ isometry_smul hz good.op) (transform ▸ isometry_smul hz' fourier))
  rw [state, transform, QS.op_smul, smul_mulVec, born_smul (by
    rw [nsq_mulVec_of_isometry _ (QS.iso_op x β good.op fourier), nsq_tensorOfTwo, nsq_ket, β.nsq_ready, one_mul])
    (by rw [norm_mul, hz, hz', one_mul])] at phased
  have gates : (ν.map QS.centeredCoset).totalVariation ((boxDecoder β).measured ψ x) ≤ 2⁻¹ ^ p := by
    refine phased ▸ (QS.tv_op_le x β supp h₀ hw unit good (good_fourierOp e) amp (ideal_fourierOp _)).trans ?_
    grw [Turns.rotError_le]
    exact errors_le B n l τq p
  have angles := ((boxDecoder β).tv_measured_le x unit (hasSum_norm_root_sq _)).trans near
  exact (PMF.tv_triangle ..).trans ((add_le_add gates angles).trans_eq (add_comm ..))

section
variable [HMode] [Phase] [Among] [Turns] [Turns.Built]

/-- The outputs of QSample: all coefficients have `|y c| ≤ 2^l / 2`. -/
abbrev Centered {k : ℕ} (l : ℕ) (y : Coefficients k) : Prop := ∀ c, 2 * |y c| ≤ 2 ^ l

/-- The job has at most one register for the advice of the decoder, and no copy of the decoder is used twice. -/
abbrev OneCopy (J : HJob) : Prop := J.Once ∧ J.r ≤ 1

/-- Steps 2 and 3 for `τ² = τq`, after a shift `x` among the small vectors `P i`: one copy of the decoder and one of its
inverse. The numbers that determine the Gaussian state are computed once and written next to the input. -/
theorem does_steps {τq : Γ.ι → ℚ} {r : Γ.ι → ℝ} {P : ∀ i, Coefficients (B i).length → Prop} (hΓ : (QCtx.of Γ).Ok)
    (hB : Poly Γ B) (frame : Poly Γ fun i => dualFrame (B i)) (hτ : Poly Γ τq) (hn : PolyU Γ n) (hl : PolyU Γ l)
    (hw : PolyU Γ w) (small : Small Γ (fun i => Coefficients (B i).length) P) (indep : ∀ i, Indep (B i))
    (rank : ∀ i, (B i).length ≤ n i) (n8 : ∀ i, 8 ≤ n i) (r0 : ∀ i, 0 < r i) (eτ : ∀ i, √(τq i) = 1 / (2 * r i)) :
    HDoes (Γ.ext _ P) (fun p => (B p.1).length * l p.1) (fun p => (B p.1).length * w p.1) (fun _ => 1) (fun _ => 2)
      (fun p _ => stepsP (B p.1) (n p.1) (l p.1) (τq p.1) p.2.1)
      (fun p β μ => Fine (fam (B p.1)) (l p.1) (n p.1) (r p.1) → μ.totalVariation ((boxDecoder β).measured
        (squareRootState (gridGaussian (fam (B p.1)) (l p.1) (1 / (2 * r p.1)))) p.2.1) ≤
          exp (-n p.1) + 2 * 2⁻¹ ^ (2 * n p.1))
      0 (fun p => Centered (l p.1)) OneCopy := by
  classical
  obtain ⟨_, _, _⟩ := Turns.Built.circuits
  have hk : PolyU Γ fun i => (B i).length := hB.un_length
  have h2n : PolyU Γ fun i => 2 * n i := Poly.un_mul (.const (UnaryNumber.mk 2)) hn
  have pos (i) : 0 < τq i := by logs [r0 i, eτ i]
  let Δ := prepCtx Γ n l (2 * n ·) B τq
  let fix i : Δ.ι := ⟨i, _, rfl⟩
  have fixed : Poly Δ _ := poly_prepData_var
  let e i := 2 * n i + Nat.clog 2 (turnCount (B i) (n i) (l i) (τq i) (2 * n i))
  have he : PolyU Δ (e ·.1) := h2n.weaken.un_add ((Poly.const 2).un_clog (poly_turnCount hB.weaken hl.weaken fixed))
  obtain ⟨w₀, hw₀, H⟩ :=
    exists_prep (Γ := Δ) (hΓ.extPar ..) hB.weaken hn.weaken he fixed (indep ·.1) (rank ·.1) (n8 ·.1) (pos ·.1)
  have hW := (hw₀.un_add hw.weaken).un_succ
  obtain ⟨hX, prep⟩ := H _ hW fun _ => by omega
  have roomy j := ((H _ (hw₀.un_add hw.weaken) fun _ => Nat.le_add_right ..).2 j).1
  let X (j : Δ.ι) := gaussianState (B j.1) (n j.1) (l j.1) (τq j.1) (w₀ j + w j.1 + 1) (2 * n j.1) (e j.1)
  have steps := hcalls_steps (Q := (QCtx.of Δ).ext _ (P ·.1)) (k := fun j => (B j.1).length) (X := fun p => X p.1)
    hk.weaken hl.weaken hW hw.weaken he (Poly.un_add fixed.snd.snd (.const (UnaryNumber.mk 5))) .var
      (hX.weaken small.weaken)
  obtain ⟨u, D, out, hJ, ho, ⟨m, hm, cost⟩, runs⟩ := steps.job (dec := fun _ => dec)
    ((PolyDec.pi (.fin hk.weaken⁺) (.zmod ((Poly.const 2).nat_pow hl.weaken⁺))).app
      (Poly.var (α := fun _ => BinaryTree))) fun _ => dec_enc
  have measured := HFast.run (N := fun _ => 1) (out := out) hJ (ho.extMono fun _ _ _ => trivial)
    (fun p => (runs p).1) (((PBd.const (1 + 1)).mul hm).weaken) (fun p => (cost p).trans_eq (one_mul _).symm)
    fun p => (runs p).2.1
  have fast :=
    measured.bind (N' := fun _ => 0) (c' := fun _ => 0) (k := fun _ c => .step [19, 5, 3] (QS.centeredCoset c))
    (.step _ (poly_cent hk.weaken⁺ hl.weaken⁺ .var))
  let job i x (h : P i x) :=
    ((HJob.mk _ _ (D ⟨fix i, x, h⟩)).run (out ⟨fix i, x, h⟩)).bind fun c => .step [19, 5, 3] (QS.centeredCoset c)
  have recorded : HFast (Γ.ext _ P) (fun p => (B p.1).length * l p.1) (fun p => (B p.1).length * w p.1) (fun _ => 1)
      (fun _ => 2) fun p =>
      (Alg.step [19, 5, 2] (Klein.ortho (fineGram (B p.1) (l p.1)) (τq p.1))).bind fun _ => job p.1 p.2.1 p.2.2 := by
    refine .step_share (poly_fineOrtho frame hτ hl).weaken fun held => ?_
    have written := le_prepCtx (p := (2 * n ·)) Ctx.Le.refl.ext.ext
      (poly_prepData hB.weaken⁺ held hn.weaken⁺ h2n.weaken⁺)
    exact (fast.le (written.cut (P := fun j : Δ.ι => P j.1) (Poly.weaken .var) fun p => p.1.2.2) :)
  refine ⟨_, recorded, fun ⟨i, x, hx⟩ => ?_, fun ⟨i, x, hx⟩ 𝓑 ready => ?_,
    fun _ => .step_bind (.bind (fun _ _ => trivial) fun c _ => .step (QS.abs_cent_le _)),
    fun ⟨i, x, hx⟩ β env μ hμ fine => ?_⟩
  all_goals
    obtain ⟨wf, calls, run⟩ := runs ⟨fix i, x, hx⟩
    replace prep := prep (fix i)
    dsimp only [fix] at prep run ⊢
  · obtain ⟨E, among⟩ := Turns.Built.some
    have mat := QS.mat_steps (β := .counter _ _ E) (l := l i) (w := w i) x (X ⟨i, _, rfl⟩) (e i)
    refine .step_bind (.bind (HJob.asks_run ⟨(run _ (Plug.good_single among)).once_of_counter wf
      (calls.trans (by decide)) fun q ne => ?_, le_rfl⟩) fun _ _ => .step)
    exact QS.template_counter x (by simpa [fix, mat, Hole.atReg, Fin.eq_zero] using! ne)
  · exact ⟨_, _, ⟨_, _, rfl, rfl, _, .rfl, by omega, roomy (fix i), rfl⟩, .bind (.step ..) fun _ _ =>
      (serves_single (J := ⟨_, _, D ⟨fix i, x, hx⟩⟩) wf (run 𝓑 ready.good).tries).bind fun _ _ => .step ..⟩
  obtain ⟨-, good, supp, amp, close⟩ := prep
  obtain ⟨unit, near⟩ := close (eτ i ▸ fine.wide (r0 i))
  have errors := tv_steps_le (l := l i) (w := w i) β x (by omega) (by omega) good supp amp unit near _
    ((run _ (Plug.good_single (β := β) env)).hasLaw wf)
  have law := ((Law.ask (S := holeSig) (L := holeLaws β) (q := ⟨_, _, D ⟨fix i, x, hx⟩⟩) rfl).map
    (out ⟨fix i, x, hx⟩)).map QS.centeredCoset
  rw [(recorded.dist_of_within hμ).unique law, ← eτ]
  exact errors.trans_eq (by ring)

variable {sq rq : Γ.ι → ℚ} (hΓ : (QCtx.of Γ).Ok) (hB : Poly Γ B) (hs : Poly Γ sq) (hr : Poly Γ rq) (hn : PolyU Γ n)
  (hl : PolyU Γ l) (hw : PolyU Γ w) (indep : ∀ i, Indep (B i)) (rank : ∀ i, (B i).length ≤ n i) (n8 : ∀ i, 8 ≤ n i)
  (pos : ∀ i, 0 < sq i) (le : ∀ i, 1 / sq i ≤ rq i)
  (grid : ∀ i, Fine (fam (B i)) (l i) (n i) √(1 / sq i : ℚ))
include hΓ hB hs hr hn hl hw indep rank n8 pos le grid

/-- P02 Appendix B.1. The finite-precision version of QSample (Appendix B.1), for `s² = sq` and `r² = rq`: one copy of
the decoder and one of its inverse. Of the printed error `e^(-n) + 4 · 2^(-2n)` the amount `2^(-2n)` is left. What
depends on the basis alone is read from `frame`. -/
theorem does_qsample_of (frame : Poly Γ fun i => dualFrame (B i)) :
    HDoes Γ (fun i => (B i).length * l i) (fun i => (B i).length * w i) (fun _ => 1) (fun _ => 2)
      (fun i _ => qsampleP (B i) (n i) (l i) (sq i) (rq i))
      (fun i β μ => Fine (fam (B i)) (l i) (n i) √(rq i) →
        μ.totalVariation ((boxDecoder β).qsample (fam (B i)) √(sq i) √(rq i)) ≤ exp (-n i) + 3 * 2⁻¹ ^ (2 * n i))
      0 (fun i => Centered (l i)) OneCopy := by
  have r0 (i) : 0 < rq i := (one_div_pos.2 (pos i)).trans_le (le i)
  have hτ : Poly Γ fun i => 1 / (4 * rq i) := (Poly.const 1).rat_div ((Poly.const 4).rat_mul hr)
  have eτ (i) : √((1 / (4 * rq i) : ℚ) : ℝ) = 1 / (2 * √(rq i : ℝ)) := by logs [r0 i]
  have h2n : PolyU Γ fun i => 2 * n i := Poly.un_mul (.const (UnaryNumber.mk 2)) hn
  have root_pos (i) : 0 < √(rq i : ℝ) := sqrt_pos.2 (by exact_mod_cast r0 i)
  have ok (i) := gridWide_shift (rank i) (n8 i) (pos i) (le i) (grid i)
  let draw i := drawG (B i) (l i) (sq i - 1 / (4 * rq i)) (2 * n i)
  have drawn : Brisk Γ (fun _ => ⊤) draw := brisk_drawG hB frame hl (hs.rat_sub hτ) h2n indep fun i => (ok i).pos.le
  have steps := does_steps (w := w) hΓ hB frame hτ hn hl hw drawn.feas.small indep rank n8 root_pos eτ
  let S (x : Γ.ι) : Interface := .fn (Coefficients (B x).length) fun _ => Coefficients (B x).length
  let L (x : Γ.ι) (β : HBox ((B x).length * l x) ((B x).length * w x)) :
      ∀ q, PMF ((coinSig ⊞ S x).Answer q) → Prop :=
    Sum.rec (fun j (ν : PMF (Fin j → Bool)) => ν = .uniformOfFintype _) fun y ν => (draw x).Out ⊤ y →
      Fine (fam (B x)) (l x) (n x) √(rq x) → ν.totalVariation ((boxDecoder β).measured
        (squareRootState (gridGaussian (fam (B x)) (l x) (1 / (2 * √(rq x))))) y) ≤ exp (-n x) + 2 * 2⁻¹ ^ (2 * n x)
  let ans (x : Γ.ι) : AllowedAnswers (coinSig ⊞ S x) := Sum.rec ⊤ fun _ => Centered (l x)
  have answers : HDoes.Answer Γ (fun x => coinSig ⊞ S x) (fun x => Sum.elim ⊤ ((draw x).Out ⊤)) _ _ (fun _ => 1)
      (fun _ => Sum.elim 0 2) (fun x _ => Sum.rec .toss (stepsP (B x) (n x) (l x) (1 / (4 * rq x)))) L 0
        ans OneCopy :=
    .add (.coins fun _ => ⟨HJob.once_ofJob _, Nat.zero_le _⟩) (steps.imp fun _ _ _ near _ => near)
  let u (x : Γ.ι) : Alg (coinSig ⊞ S x) _ := (draw x).inl.bind fun y => (ask (S := S x) y).inr
  have timed {ans} (short : ShortAns Γ ans) : Brisk Γ ans u :=
    .bind (drawn.mono fun _ _ _ _ => trivial).inl ((short.le Ctx.Le.refl.ext).askRight (by exact Poly.var))
  have asks x : (u x).Asks (ans x) (Sum.elim ⊤ ((draw x).Out ⊤)) :=
    .bind (.inl fun _ _ => trivial) fun y out => .ask ((out_inl.1 out).mono fun _ _ _ => trivial)
  have count x : (u x).total (ans x) (Sum.elim 0 2) ≤ (2 : ℕ) := by
    have coins : (draw x).inl.total (ans x) (Sum.elim 0 2) ≤ (0 : ℕ) := (total_subst_le (ans := ⊤) (p := 0)
      (fun _ _ _ _ => trivial) fun j _ => total_ask_le (S := coinSig ⊞ S x) (.inl j)).trans total_zero
    exact (total_bind_le (y := 2) coins fun y _ => total_ask_le (S := coinSig ⊞ S x) (.inr y)).trans (by simp)
  refine (HDoes.calling answers (fun _ => timed) asks count).imp ?_ ?_
  · intro i β μ law fine
    obtain ⟨O, good, dist⟩ :=
      law (Sum.rec (fun _ no => (no trivial).elim) fun _ no => ⟨.pure (0 : Coefficients _), (absurd · no)⟩)
    have coins : (draw i).inl.Dist (.one O) _ :=
      Law.subst (dist_drawG _ _ _ _) fun j _ => .ask (congrArg singleton (good (.inl j)))
    have e₂ : √(√(sq i : ℝ) ^ 2 - (1 / (2 * √(rq i : ℝ))) ^ 2) = √((sq i - 1 / (4 * rq i) : ℚ) : ℝ) := by
      rw [← eτ, sq_sqrt (by exact_mod_cast (pos i).le), sq_sqrt (by have := r0 i; positivity), ← Rat.cast_sub]
    rw [dist.unique (coins.bind fun y _ => .ask rfl), Decoder.qsample, shiftLaw, e₂,
      ite_eq_right (sqrt_pos.2 (by exact_mod_cast (ok i).pos)).ne']
    exact (PMF.tv_bind_bind_le ((indep i).tv_drawGLaw (ok i) (by linarith [n8 i])) fun y hy => good (.inr y)
      ((Law.out (dist_drawG _ _ _ _) hy).mono fun _ _ _ => trivial) fine).trans (by linarith)
  · exact fun _ _ ⟨_, _, out⟩ => out

/-- The same for a single call, which begins with the data of the basis. -/
theorem does_qsample :
    HDoes Γ (fun i => (B i).length * l i) (fun i => (B i).length * w i) (fun _ => 1) (fun _ => 2)
      (fun i _ => qsampleP (B i) (n i) (l i) (sq i) (rq i))
      (fun i β μ => Fine (fam (B i)) (l i) (n i) √(rq i) →
        μ.totalVariation ((boxDecoder β).qsample (fam (B i)) √(sq i) √(rq i)) ≤ exp (-n i) + 3 * 2⁻¹ ^ (2 * n i))
      0 (fun i => Centered (l i)) OneCopy :=
  .share (poly_dualFrame (poly_gramL hB).matrix_inv indep) (does_qsample_of (hΓ.extPar ..) hB.weaken hs.weaken hr.weaken
    hn.weaken hl.weaken hw.weaken (indep ·.1) (rank ·.1) (n8 ·.1) (pos ·.1) (le ·.1) (grid ·.1)
    (Poly.var.congr fun x => x.2.2))

end

/-- The error is at most the bound `e^(-n) + 4 · 2^(-2n)` of Appendix B.1. -/
theorem Decoder.nearQ_of_le {d k l n : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] {U : Decoder k l Z}
    {b : Fin k → Vec (Fin d)} {s r : ℝ} {μ}
    (h : PMF.totalVariation μ (U.qsample b s r) ≤ exp (-n) + 3 * 2⁻¹ ^ (2 * n)) :
    U.NearQ b n s r μ := h.trans (by gcongr; norm_num)

theorem Fine.grid {d l n : ℕ} {B : List (QVec d)} {sq rq : ℚ} (fine : Fine (fam B) l n √rq) (le : 1 / sq ≤ rq) :
    Fine (fam B) l n √(1 / sq : ℚ) := fun j => le_trans (by gcongr) (fine j)

end QL.P02
