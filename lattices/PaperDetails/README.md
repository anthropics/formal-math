# PaperDetails: what the papers say beside their theorems

This folder continues `PaperDefs/`, in the same words and namespaces. `Pnn.lean` (for paper 1 the files of its parts)
states, for paper nn,

* theorems, and some propositions and lemmas, that are steps of proofs or analyses of subroutines,
* some remarks, examples and sentences of the running text,
* theorems of `PaperDefs/` in a detailed form (`…_detailed` or a more telling suffix), which writes out the printed
  algorithm or construction, adds clauses of the running text, or joins several statements.

The folder `Pnn/` has the definitions and constructions that these statements read, `Common/` the general ones. What a
paper says of «the algorithm of Theorem X» is stated for every program that has the properties in Theorem X, or for the
program of that statement.

Defined here, though they look like Mathlib's: `PMF.{real, expectation, totalVariation, uniformOnSet, bernoulliReal, mix,
samples, tries}` (`expectation` is `0` if the series does not converge), `Measure.totalVariation`,
`Matrix.{bilin, sesq, ofPairs}`, `List.chunk`, `LinearMap.BilinForm.{IsUnimodular, IsIntegralOn, dualLattice, dualFamily,
gramSchmidt, proj, coords}`. Inside their namespaces `P01.normalize`, `P02.measure`, `P04.{measure, gradient, IsReduced}`
and `Sieve.{Representation, Tree}` hide names of Lean or Mathlib.

The folder imports Lean's libraries, Mathlib, `CryptoDefs` and `PaperDefs`. The proofs are in `../proof/QL/Papers/` and
`../proof/QL/Named/`. `lake build PaperDetails`, in the root of the project, builds these statements alone.
