# Scope of the priority check

Search date 2026-12-13, Pacific time. The mathematical claim checked here is a disproof of a published universal equality. It is separate from the historical question of who first noticed it.

## Primary source

- J.-B. Liu, M. F. Nadeem, H. M. A. Siddiqui and W. Nazir, [Computing Metric Dimension of Certain Families of Toeplitz Graphs](https://doi.org/10.1109/ACCESS.2019.2938579), IEEE Access 7 (2019), 126734-126741. [Author-posted full text](https://www.researchgate.net/publication/335508336_Computing_Metric_Dimension_of_Certain_Families_of_Toeplitz_Graphs). We checked the graph definition, resolving-set definition, Theorem 9 and Case 1 of Proof 9. The theorem begins on 126737. The DOI metadata retrieved from Crossref showed no linked update in the inspected fields.

## Related results and limits of the claim

- Knor, Sedlar and Škrekovski, [Remarks on the vertex and the edge metric dimension of 2-connected graphs](https://arxiv.org/pdf/2203.07335), Theorem 14. For s=2 the graph consists of three internally disjoint paths between vertices 2 and t+1, with lengths 2, 2 and t-1. The paths of length 2 go through vertices 1 and t+2. For odd t ≥ 7, the known theorem implies dimension 2. Thus an earlier theorem already implies exceptions to Liu et al. We do not claim priority for the nine-vertex dimension, or for the first mathematical implication that Theorem 9 is false.
- For s ≥ 3 there are 2s-2 degree-three vertices. This rules out a theta graph, which has just two. The twelve-vertex case and the growing family are the useful part of this note.
- The [2022 paper on generalized families](https://doi.org/10.1155/2022/9155291) concerns other step sets. The [doubly resolving set paper](https://www.techscience.com/CMES/v135n3/50493/html) discusses the single long steps 2, 3 and 4. The [formal-papers-2023 project](https://github.com/google-deepmind/formal-papers-2023/tree/main/arxiv/2311.03147) contains related errata for local fractional metric dimension, a different invariant.

## Searches

- [OpenAlex citing works](https://api.openalex.org/works?filter=cites:W2970222247&per_page=100) returned 58 records. We screened titles and followed the most relevant papers. We also checked searches on Toeplitz graph titles and abstracts.
- Web searches combined the original title, DOI, author names, Toeplitz graphs, metric dimension, odd steps, theorem 9, correction, counterexample, erratum, and resolving pair, including searches targeting GitHub Gists. Indexed gist coverage is incomplete.
- GitHub public issue and PR search, repository README search, and authenticated code search included the DOI, "Toeplitz graphs" with "metric dimension", and "Toeplitz" with "metric dimension" in Lean. We inspected the relevant DeepMind files.
- We queried arXiv and Zenodo for Toeplitz with "metric dimension" and Palomar for Toeplitz. We found no explicit earlier correction of Theorem 9 or proof of the full parameter range in this note. Searches can miss equivalent graph descriptions, unindexed work, inaccessible manuscripts and recent submissions. No claim of first discovery has been verified.

## Suggested wording

Using Finquiry's Lean audit, we verified an infinite family of counterexamples to a 2019 graph theory theorem. The twelve-vertex example can be checked by hand. An earlier theta-graph result covers the smallest subfamily.
