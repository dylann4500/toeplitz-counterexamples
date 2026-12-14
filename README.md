# Two landmarks suffice for a family of Toeplitz graphs

Theorem 9 of [Liu et al. (2019)](https://doi.org/10.1109/ACCESS.2019.2938579) says that graphs in a certain family require three landmarks to identify every vertex by its distances. **Here is one where two suffice.** Pick any row in the table. No other vertex has the same pair of distances.

![A path on 12 vertices with three extra edges joining 1 to 10, 2 to 11 and 3 to 12. The distance pairs to vertices 1 and 4 are all distinct.](graph.png)

[Read the two-page proof](Toeplitz-note.pdf) · [Inspect the Lean theorem](Toeplitz.lean) · [Check the verification log](replay.txt) · [Review the prior art](PRIOR-ART.md)

Run `python3 verify.py` to check the example and find every resolving pair. No packages, model access or cloud account required.

**What we verified.** An infinite family violates the published equality. Codex found the examples and wrote the proof in Lean 4. [Finquiry](https://github.com/dylann4500/finquiry) supplied the Lean audit, and Nanoda independently checked the exported proof.

**What remains open to review.** The note has not been peer reviewed. An [earlier theorem on theta graphs](https://arxiv.org/abs/2203.07335) already implies the smallest subfamily. The example above has four vertices of degree three and falls outside that class. We welcome references to previous corrections or other results implying the larger family.

## The result

Liu, Nadeem, Siddiqui and Nazir, [IEEE Access 7 (2019), Theorem 9](https://doi.org/10.1109/ACCESS.2019.2938579), give metric dimension 3 for the Toeplitz graph with vertex differences 1 and t whenever t is odd, t ≥ 5 and n ≥ t+2. Their [paper](https://www.researchgate.net/publication/335508336_Computing_Metric_Dimension_of_Certain_Families_of_Toeplitz_Graphs) uses vertex labels 1 through n.

For n = 12 and t = 9, draw a path from 1 through 12. Add exactly three edges, {1,10}, {2,11} and {3,12}. Distances to vertices 1 and 4 give the following identifiers, in vertex order.

    (0,3) (1,2) (2,1) (3,0) (4,1) (5,2)
    (4,3) (3,4) (2,5) (1,4) (2,3) (3,2)

They are pairwise distinct. Every vertex has two neighbors at distance one, so no single vertex resolves. The dimension is exactly 2. On page 126737, Case 1 of Proof 9 uses a vertex of index t+i+a when treating the pair with indices i and i+a. Here i=1, a=3 and t+i+a=13.

More generally, for s ≥ 2 and t ≥ 2s+3, the metric dimension at n=t+s is exactly 2. Landmarks 1 and s+1 suffice. Taking t=2s+3 for every s ≥ 3 gives an infinite family contradicting the original statement, with an unbounded number of degree-three vertices. We make no classification claim for parameters outside the proved range.

## Verify in seconds with Python

Run `python3 verify.py` on Python 3.9 or newer. There are no dependencies. Breadth-first search and Floyd-Warshall compute distances separately. The script checks all singletons and pairs in the 12-vertex and 9-vertex examples, then tests the formula for the landmarks on 1,176 family members with odd t ≤ 101. The transcript is in verification.txt.

## Replay the proof

With Lean managed by elan and [Finquiry](https://github.com/dylann4500/finquiry) checked out, run from the directory containing this README.

```sh
lake exe cache get
FINQUIRY_CHECK=/path/to/finquiry/bin/lean-check ./replay.sh
```

For just the Lean theorem, run `lake env lean Toeplitz.lean` after the cache step. The pinned toolchain includes the separate Nanoda checker used in the full replay. The local replay used existing cached dependencies. The zip omits caches and compiled objects.

| Item | Detail |
|---|---|
| Lean | 4.37.0-rc2 |
| Mathlib | 0c200c9b54fe785fbaeea52be8f47c60245788bc |
| Finquiry | [d7be77a](https://github.com/dylann4500/finquiry/tree/d7be77a512ac3cb44e140be8ac24c1ed503b2aa9) |
| Proof audit | Finquiry lean-check, standard axioms only |
| Replay | Lean checker on the module and exported proof, then Nanoda 0.4.31 on the export |
| Files | Toeplitz.lean, lean-check.txt, nanoda.txt, replay.txt, verification.txt |

An optional direct lean4lean invocation rejected the compiled module header before checking any theorem. No lean4lean result is claimed. Nanoda checked the exported declarations independently. No model credentials or cloud compute are used by the replay.

## Formalization map

- `graph n t` uses vertices of type Fin n. Label x in Lean is vertex x+1 in the paper. The adjacency formula is symmetric, forbids loops and uses ordinary label differences without modular wraparound.
- `Resolves` means that equality of all distances to the chosen set implies equality of vertices. The distance is Mathlib's SimpleGraph.dist. `metricDimension` is the infimum of resolving-set sizes over the natural numbers. The proof exhibits a resolving set so that this infimum is attained.
- `Theorem9` states the full claim universally. Step 1 ensures connectivity. The formal proof of `connected` covers all the witnesses. `theorem9_false` proves the negation using the twelve-vertex graph.
- `exact_distance` proves a shortest-path certificate by descent and an inequality along every walk. `left_dist` and `inner_dist` certify the formulas, `landmarks` proves injectivity, and `two_neighbors` rules out a singleton. `family` proves the general equality without requiring odd t. `growing_family` checks all the original hypotheses for the subfamily t=2s+3.
- Paper-to-Lean correspondence and priority remain matters for human review. The handwritten proof, script and Lean file were prepared in the same Codex session. The software checks do not establish priority.

## Role of Finquiry

The earlier Claude work supplied a research queue, a record of failed novelty checks and a cached Lean environment. Codex searched for the Toeplitz example, derived the general family and wrote the proof and checkers. Finquiry's lean-check audited the Lean code for compilation, proof gaps and nonstandard axioms. This was a selective use of Finquiry. No unattended research loop or independent agent referee was run.

## Credit and licensing

Research direction and publication by [dylann4500](https://github.com/dylann4500). Codex performed the search and prepared the proof, verification scripts and note with Finquiry. For citation details, see [CITATION.cff](CITATION.cff).

The original Lean source, verification scripts and workflow configuration are distributed under the [MIT License](LICENSE), to the extent copyright applies. The research note, figure and accompanying prose are outside that license. All applicable rights in those materials are reserved by dylann4500. Cited works and dependencies retain their own terms.
