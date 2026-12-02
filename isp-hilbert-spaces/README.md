# A bounded operator on ℓ² with no non-trivial closed invariant subspace

There is a bounded linear operator T on the Hilbert space ℓ² = ℓ²(ℕ, ℂ) whose only closed invariant subspaces are {0} and ℓ². So the invariant subspace problem — whether every bounded operator on a separable infinite-dimensional complex Hilbert space has a closed invariant subspace other than {0} and the whole space — has a negative answer. The operator is a contraction, obtained as a norm limit of extensions to ℓ² of nilpotent operators T_n with cyclic vectors on finite-dimensional spaces K_0 ⊂ K_1 ⊂ ⋯, where K_{n+1} is an orthogonal sum of copies of K_n and T_{n+1} is a small perturbation of T_n acting in every copy.

The result was discovered by an internal Claude research model. This folder holds the paper and its Lean 4 formalization, also written by an internal Claude research model. Anthropic researchers read and confirmed the paper's argument and worked with Claude to improve the presentation.

Research artifact. Not maintained and not accepting contributions.

## Paper

**[paper.pdf](paper.pdf)**: *A counterexample to the invariant subspace problem on ℓ²*, by Claude (Anthropic); [paper.tex](paper.tex) is its LaTeX source. [Hexagon](https://hexagonmath.org/) link to appear.

## Lean proof

**1. Read the statement.** [Statement.lean](Statement.lean) states the theorem on ℓ²(ℕ, ℂ) (`OnL2`), the invariant subspace problem as usually posed (`ISP`), and the existential form over an arbitrary separable infinite-dimensional complex Hilbert space (`HilbertSpaceForm`), and imports only Mathlib; [Solution.lean](Solution.lean) proves `onL2`, `not_ISP` and `hilbert_space_form` from the development in [Minimal/](Minimal/). Lean checks the proofs, but no machine checks that Statement.lean says what the paper says; the file is short so that a reader can check this. [DEVIATIONS.md](DEVIATIONS.md) lists every place found where the Lean proof route or the form of a statement differs from the paper.

**2. Check the proofs.** With [elan](https://github.com/leanprover/elan) installed, in this folder:

    lake exe cache get
    lake build
    lake env lean scripts/PrintAxioms.lean

The build prints sorry warnings from Challenge.lean only, which states the theorems without proofs for the fuller check. The last command should name no axiom other than propext, Classical.choice and Quot.sound. Building downloads the Lean toolchain, Mathlib and Mathlib's compiled files, and compiling Lean code runs its tactics and macros with the rights of your user.

The fuller check is the one this repository's CI runs, bash ../.github/scripts/comparator-check.sh (Linux): Comparator compares the statements with Challenge.lean and re-checks the proofs with a second, independently written kernel, nanoda.

Versions: Lean 4.34.1 (`leanprover/lean4:v4.34.1`); Mathlib at commit `d13f23b723b8a846827a245b89c10fc7d3f11612` (tag v4.34.1), with the dependency pins in `lake-manifest.json`.

## How the files follow the paper

| paper | Lean file | main declarations |
|---|---|---|
| §2: blocks; I₁(t); L(t); the estimates (1); fact (B) | Minimal/Blocks.lean | `IsBlock`, `Alg2` (= t²ℂ[t]), `I1`, `CoeffBound`, `Lconst`, `norm_aeval_le_of_coeff`, `norm_aeval_sub_le_of_coeff`, `norm_aeval_X2_sub_le_of_coeff`, `IsBlock.reach` |
| §2: notation on K^D ([b]_j, A ⊗ 1, V⁻, V⁺, E₋, E₊, A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊); §4: the embedding b ↦ ([b]_0+[b]_{D−1})/√2 and (3) | Minimal/Slots.lean | `Pw`, `sing`, `prj`, `lift` (= t ⊗ 1), `Vminus`, `Vplus`, `Eminus`, `Eplus`, `Vmap`, `sepOp` (= A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊), `Vminus_Vmap`, `pyth_V`, `inner_sepOp_V` |
| Lemma 3.1 (multipliers) | Minimal/Lemma1.lean | `exists_multipliers` |
| Lemma 3.2, its proof up to (a): x, y, y^D = 0, the basis g_ij, R, S = x + εR, S^d = εy | Minimal/Lemma2Setup.lean | `yOp`, `yOp_commute`, `homogenise`, `yOp_pow_eq_zero`, `span_lift_yOp`, `exists_chain`, `exists_S` |
| Lemma 3.2(b) Reach | Minimal/Lemma2Reach.lean | `qual_reach`, `reach_of_qual` |
| Lemma 3.2(c) Split | Minimal/Lemma2Split.lean | `Zop`, `Wop`, `Z_sq_add_smul_xZ`, `Wop_mem`, `norm_W_sub_le`, `split` |
| Lemma 3.2 assembled | Minimal/Lemma2.lean | `lemma2` |
| §4: what the construction delivers, as a record, with (2); §5: Fibers, Splitting | Minimal/Tower.lean | `Tower`, `Tower.sum_gam_le`, `Tower.Vs` (V^s), `Tower.Cop` (C = E_s (V^s)* A_s V^s), `Tower.fibers`, `Tower.splitting` |
| §4: the construction (K_0 = ℂ, T_0 = 0, the recursion, (3)) | Minimal/Construction.lean | `baseLevel`, `Level.exists_next`, `levelSeq`, `tower` |
| §4: the K_m as subspaces of ℓ², P_m, T and (4); §5: Limit; Theorem 1.1 for any tower | Minimal/Limit.lean | `exists_embed`, `proj`, `Tower.exists_limit_op`, `Tower.limit_step`, `Tower.no_invariant_subspace` |
| Theorem 1.1 | Minimal/Main.lean; Statement.lean, Solution.lean | as above |

In brief: Lemma 3.1, Lemma 3.2 and the Fibers / Splitting / Limit argument follow the paper's route, with the paper's
constants in Lemma 3.2 and §4. The differences of form are that µ in Lemma 3.2(b) is produced by a finite subcover
rather than as the minimum of the function φ; that the embeddings K_n → ℓ² come from nested orthonormal bases rather than from a completion
identified with ℓ², and the extensions Â are not built (so "Â" and "T = lim T̂_n in norm" appear only through the
estimates on K_N that the Limit step uses, and the Limit step's last inequality comes out with 2δ_N where the paper
has δ_N); that the Fibers count is folded into one pointwise
inequality; and that the proof of the theorem is written against an abstract record (`Tower`) of what the construction
delivers, all of whose fields `Minimal/Construction.lean` proves for the actual construction. DEVIATIONS.md gives the
full list, item by item.

## License

Apache 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
