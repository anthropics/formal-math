# DEVIATIONS — where the Lean development does not follow the paper word for word

"The paper" is *A counterexample to the invariant subspace problem on ℓ²*; section, lemma and equation numbers below are the paper's.

Theorem 1.1, Lemma 3.1 and Lemma 3.2 (a)(b)(c) are *stated* as in the paper (with the additions listed under F4), in the Lean
spelling recorded in each file's header
(K^D is `Pw d K` with D = d + 1; t ⊗ 1 is `lift d t`; Re⟨Av, w⟩ is `(⟪w, A v⟫_ℂ).re`; A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊ is
`sepOp d A₊ A₋`; I₁(t) is `I1 t`; L(t) is `Lconst t`, a bound ≥ 1 as in §2, not necessarily the least one).  This file lists every place found where the *proof route* or the
*form of a statement* differs from the paper, so that the difference between what Lean checks and what the text says can be
weighed item by item.

## Proof routes

**R1. Lemma 3.1 — follows the paper.**  Minimal/Lemma1.lean: h = (1 + w)^{−1/ν} as Mathlib's
`PowerSeries.binomialSeries ℂ (−1/ν)`, h^ν(1 + w) = 1 by additivity of the exponent, |c_k| ≤ 1/ν for k ≥ 1, the
truncation G with G^ν(1 + w) ≡ 1 mod w^N, g(z) = G(−z²) (the truncation of (1 − z²)^{−1/ν} below degree d),
factorisation of g over ℂ as ∏(1 − ρ⁻¹z) over its roots, the bound "1 ≤ Σ|c_m||λ_i|^{−m} < dτ^{−d}/ν" (realised
as N'·τ^{−2N'}/ν with N' = ⌊(d−1)/2⌋ the number of non-constant terms of g — a smaller bound using the even powers,
so the threshold for ν is N'τ^{−2N'} rather than the paper's dτ^{−d}, and the resulting D, which keeps only the
non-zero λ_i, is not the paper's ν(d−1) + 2d + 1; neither enters the statement), ν copies of the λ_i plus 2d − 1 zeros, ends ∓1.  Two details: the argument needs τ ≤ 1 (as the
paper assumes) and the Lean statement allows any τ > 0, so it runs with min(τ, 1); d = 0 is allowed and trivial.

**R2. The proof of Lemma 3.2 up to (a) ("y^D = 0", "The operator S") — follows the paper** (Minimal/Lemma2Setup.lean):
"∏(y − u_i x) = 0 … is y^D" is `flagProd_apply_eq_zero` + `homogenise`; the basis g_ij and R are `exists_chain`
(R is defined on the basis x^a y^i [e]_0 by R(x^{d−1} y^i e) = y^{i+1} e, else 0 — the paper's R); its
conclusions are "S is a block [of size dD]" and "S^d = εy" for every ε ≠ 0; the paper's "S^{i+dj}[e]_0 = ε^j g_ij" is
the internal step (h2/h3 in the proof) by which cyclicity is shown, not a stated conclusion.  The facts of §2,
"ran t^k … equals ker t^{d−k}" and (B) "ℂ[t]v = ran t^k", are not stated as such anywhere; what the proof uses of them
is `IsBlock.reach` (if ξ ∉ ran t^k, t^k v = 0 and 2k + 1 ≤ dim, then some A ∈ t²ℂ[t] has Aξ = v) and
`IsBlock.finrank_eq` (dim K = d).

**R3. Lemma 3.2(b) — same content, µ produced differently.**  The algebra (v_0 ≠ 0, w_{D−1} ≠ 0 ⇒ S²ℂ[S]v ∋
[w_{D−1}]_{D−1}) is `qual_reach`: it applies `IsBlock.reach` with k = d², whose hypothesis 2d² + 1 ≤ Q it derives from
D ≥ 2d + 1 (the paper uses Q − d² ≥ d² + d; both follow from D ≥ 2d + 1, Q = dD), together with (y^d v)_0 = 0 and y^d[b]_{D−1} = 0.  The paper then
defines µ as the minimum over the compact set of the continuous function φ(v, w) = max_{A ∈ I₁(S)} Re⟨Av, w⟩.
`reach_of_qual` instead covers the same compact set {‖v‖, ‖w‖ ≤ 2, ‖V⁻v‖, ‖V⁺w‖ ≥ ½} by the increasing open sets
U_n = {(v, w) : ∃ A ∈ I₁(S), Re⟨Av, w⟩ > 1/(n+1)} and takes µ = 1/(n+1) for an n whose U_n covers.  No maximum
function is introduced; conclusion (b) is the paper's verbatim.

**R4. Lemma 3.2(c) — follows the paper**, constants included (‖y − Z‖ ≤ 2τ, ‖y‖ ≤ 2, Z² ± xZ = 2x²E±, W± ∈ S²ℂ[S]
from S^d = εy, ‖W± − x²E±‖ ≤ ½(6τ + 3τ), ‖G₀ − C‖ ≤ 2(9/2 + 1)Lτ ≤ β = 12Lτ, G = G₀/(1 + β), ‖G − C‖ ≤ 24Lτ).
The algebra is done with a general complex shift weight η, ‖η‖ ≤ τ, in place of the paper's η = τ, and `lemma2`
sets η = τ.

**R5. Fibers — the count is folded into one inequality.**  The paper: Chebyshev twice ("‖V^s v − a‖ ≥ ¼ for at most a
quarter of the s"), then at least half the s are good, each contributing ≥ µ.  `Tower.fibers` proves instead, for
every s, Re⟨A_s V^s v, V^s w⟩ ≥ µ(1 − 16‖V^s v − a‖² − 16‖V^s w − b‖²) (for good s because the right side is
≤ µ ≤ the left side by Reach; for bad s because the right side is ≤ 0 = the left side), and averages it with
E_s‖V^s v − a‖² ≤ 1/64.  Same estimate, same constants (¼, 5/4 ≤ 2, 7/8 − √2/4 > ½, µ/2).  Form: `Tower.fibers` is stated at base
level b = n − 1 with a, b given as vectors a0, b0 ∈ K_{n−1} satisfying 7/8 ≤ ‖a0‖, ‖b0‖ ≤ 1 and ‖v − a‖, ‖w − b‖ ≤ 1/8
as hypotheses (the Limit step supplies a0 = J_{n−1}*ξ etc.); sign strings s : Fin k → Bool carry the top level at
index 0.

**R6. Splitting — follows the paper; Limit — follows the paper up to one constant.**  C is *defined* by the recursion "sort by s_N" (C = C₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕
C₊ with C± of the same form one level down) and the averaging formula ⟨Cv, w⟩ = E_s⟨A_s V^s v, V^s w⟩ is proved
(`Tower.inner_Cop`), rather than the other way round.  In the Limit step (`Tower.limit_step`, Minimal/Limit.lean) the
displayed inequality is proved in contrapositive form — assuming ⟨q(T)ξ, ζ⟩ = 0 for all q it concludes µ/4 ≤ 2δ_N
(from µ/2 − ρ_N − γ_{N+1} − 2δ_N ≤ 0 and ρ_N + γ_{N+1} ≤ µ/4) — with **2δ_N where the paper has δ_N**: the paper uses ‖Â‖ ≤ 1, and since Â is not
built here (F1) the term is bounded through ‖q(T)‖ ≤ 1 + γ_{N+1} ≤ 2 instead.  Harmless (δ_N → 0 gives the
contradiction either way, `Tower.no_invariant_subspace`), but not the paper's constant.

**R7. Smaller route differences.**  `span_lift_yOp` proves that the g_ij span K^D by a triangular induction on
slots rather than by the paper's "the span is invariant under x, y, contains slot 0, and (y − u_jx)[b]_j = τ[b]_{j+1}";
`exists_chain` obtains S^d = εy first and S^Q = (εy)^D = 0 from it, where the paper derives S^Q = 0 from the chain and
then S^d = εy; `IsBlock.reach` (the consumed form of (B)) is proved with polynomials (the largest power of X dividing
g, then Bézout) rather than with the chain of ranges; the existence of L(t) (`exists_coeffBound`) is by coordinates on
a basis of t²ℂ[t] rather than by compactness, and `Lconst t` is some bound ≥ 1, in fact ≥ the paper's L(t); in
Lemma 3.2(b) the Lean first gets ⟨A₀v, w⟩ ≠ 0 and rotates the phase (`rescale_phase`) where the paper has a positive
value directly; and the norm equalities "its norm is max ‖A±‖", "A ⊗ 1 … with the same norm", ‖V^±‖ = √2 and the
middle equality of (3), and "dim K_{m+1} ≥ 3 dim K_m", are proved only as the inequalities the argument uses
(≤, ≤, ≤ √2, the outer inequality, dim K_n < dim K_{n+1}).

## Forms of statements

**F1. The space, P_m, Â, T.**  The paper (§4): the completion of ⋃K_m is unitarily equivalent to ℓ²; an equivalence
is fixed and the K_m are regarded as subspaces of ℓ² (the coordinates of ℓ² play no role); A ↦ Â an isometric
homomorphism B(K_n) → B(ℓ²), with Â acting as A ⊗ 1 ⊗ ⋯ ⊗ 1 on each K_m; T = lim T̂_n in norm, ‖T − T̂_n‖ ≤ 2τ_{n+1}
(4); in the Limit step ‖q(T) − Â‖ ≤ 4L_Nτ_{N+1}.  Lean (Minimal/Limit.lean): the argument is written for any complete
space H with isometries J_n : K_n → H, J_{n+1} ∘ V_n = J_n, of dense union, and H is then taken to be ℓ²(ℕ, ℂ), with
the J_n built from nested orthonormal bases (so each K_m becomes the span of the first dim K_m unit vectors; no
completion or unitary-equivalence step); P_m = J_m J_m*; T is the strong limit of the operators J_m T_m J_m* (T_m
extended by zero), with ‖T‖ ≤ 1 and ‖T(J_n b) − J_n(T_n b)‖ ≤ 2τ_{n+1}‖b‖ (this is ‖T − T̂_n‖ ≤ 2τ_{n+1} restricted
to K_n).  The operators Â and the homomorphism property are not constructed; the Limit step uses in their place
‖q(T)(J_N v) − J_N(q(T_N)v)‖ ≤ 2(Σ i|q_i|)τ_{N+1}‖v‖ ≤ γ_{N+1}‖v‖ and ‖q(T)‖ ≤ ‖q(T_N)‖ + 2(Σ i|q_i|)τ_{N+1},
which is what "(1), (4) give ‖q(T) − Â‖ ≤ 4L_Nτ_{N+1} ≤ γ_{N+1}" and "‖Â‖ ≤ 1" are used for.

**F2. The abstract tower.**  The proof of the Theorem (Fibers, Splitting, Limit) is written against a record
`Tower` (Minimal/Tower.lean) whose fields are exactly what the Construction delivers: the spaces and operators, the
embeddings and V∓, τ_n, µ_n, and, as further fields (hypotheses for the Fibers/Splitting/Limit files): Lemma 3.2(a) in
the form of its two consequences ‖T_{n+1}b − T_n b‖ ≤ τ_{n+1}‖b‖ (b ∈ K_n) and ‖p(T_{n+1})‖ ≤ ‖p(T_n)‖ + (Σ i|p_i|)τ_{n+1}
(the paper's "‖S − t ⊗ 1‖ ≤ τ" itself is proved in `lemma2` and these are derived from it in `Construction`), (b), (c) in
bilinear form (below), the identities (3), the paper's inequalities τ_0 = µ_0 = 1, τ_{n+1} ≤ τ_n/2,
γ_{n+1} ≤ 2^{−n−3} µ_k for each k ≤ n (equivalently ≤ 2^{−n−3} min(µ_0..µ_n)), ‖T_n‖ + τ_{n+1} ≤ 1, and
dim K_n < dim K_{n+1} (the paper has dim K_{m+1} ≥ 3 dim K_m; used to make the space infinite-dimensional).
Minimal/Construction.lean builds such a record from `lemma2`.  In the record, Split (c) is carried as a bound on
bilinear forms, |⟨Gv, w⟩ − ½(⟨A₊V⁺v, V⁺w⟩ + ⟨A₋V⁻v, V⁻w⟩)| ≤ γ‖v‖‖w‖, which `Construction` derives from the
operator-norm statement of `split` via ⟨(A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊)v, w⟩ = ½(…) (`inner_sepOp_V`), and which
`Tower.split_op` turns back into ‖G − ½((V⁺)*A₊V⁺ + (V⁻)*A₋V⁻)‖ ≤ γ for the coordinate-free operator used in
Splitting.  The two operators agree on K_{n+1} = K_n^D; only the packaging passes through bilinear forms.

**F3. The recursion's bookkeeping.**  The paper picks τ_{n+1} with two constraints and checks the hypothesis of
Lemma 3.2 by induction.  `Level.exists_next` takes τ_{n+1} = min(τ_n/2, 2^{−n−3}µmin_n/(24L_n)) explicitly and carries the
invariant ‖T_n‖ + τ_n ≤ 1 and the running minimum µmin_n = min(µ_0, …, µ_n) as fields; (2), Σ_{m>n} γ_m ≤ µ_n/4, is
proved in the finite form Σ_{j<k} γ_{n+1+j} ≤ µ_n(¼ − 2^{−k−2}) (`Tower.sum_gam_le`).

**F4. Hypotheses weakened, conclusions added, things left unstated.**  Lemma 3.1 is proved for every d ≥ 0 and τ > 0 and
also records D ≥ 2 (`1 ≤ d` in the Lean indexing).  `IsBlock t d` is phrased as "t has a cyclic vector whose annihilator
is (z^d)" (dim K = d and t^d = 0 are then theorems), and d ≥ 1 is carried as a separate hypothesis where needed.
`CoeffBound` asserts neither uniqueness of p_A nor the degree bound deg p_A < d − 2, only A = p_A(t)t² with
Σ(i+1)|c_i| ≤ L and L ≥ 1.  `lemma2` carries, besides (a)(b)(c), the size dD of the block (K^D, S) (from the
paper's proof text, Q = dD; needed to iterate).  In Lemma 3.2(c) the hypotheses are the properties of S that the proof
establishes (‖S − x‖ ≤ τ, ‖S‖ ≤ 1, S^d = εy with ε ≠ 0) rather than "the S of the lemma".  Technical: several lemmas about operators on K^D carry
`[FiniteDimensional ℂ K]` as a section hypothesis, which instance search then picks up, even where the mathematics of the
lemma does not need it; K is finite-dimensional throughout the paper.

**F5. Nothing extra is claimed.**  The Theorem is the paper's.
