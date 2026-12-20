# JSP-000126 · An infinite graph forcing triangles but not four-cliques

**Scope: the literal [catalog graph question](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0101-0200.md#JSP-000126), not a prize claim or an ordinal partition proof.**

Take six disjoint copies of the natural numbers and join exactly the pairs
in different copies. This gives a countably infinite simple graph.

* **forces_three**: take one vertex from each part. Of the five edges from
  the first vertex, three share a color. If any pair of their endpoints
  has that color, we have a triangle through the first vertex. Otherwise
  the three endpoints make a triangle of the other color.
* **avoids_four**: group the six parts into two triples. Color edges within
  a triple red and edges between triples blue. A red clique uses at most
  three parts, a blue one at most two, and neither can repeat a part.

[graph_counterexample](Proof.lean) uses unordered pairs. Colors on nonedges
are ignored; any edge coloring extends by coloring all nonedges red.
The [independent check](../../Verification/P000126.lean) uses symmetric
functions and injective clique maps, and witnesses infinity by embedding ℕ.

[Erdős 118](https://www.erdosproblems.com/118) asks an asymmetric question
on a **complete** graph: red must contain a copy of the original type,
or blue must contain a specified finite clique. For the ordinal
α = ω^(ω²), [Erdős 591](https://www.erdosproblems.com/591) reports the
positive case at three; [Larson](https://doi.org/10.2307/2586684) gives
the negative case at five. A countably infinite red subset need not have
order type α. Our graph argument establishes neither ordinal relation.

Original Lean implementation of elementary Ramsey arguments with OpenAI
Codex assistance. No third-party proof files included; no novelty claim.
