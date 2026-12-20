# JSP-000532 · Why distinct summands matter

**Scope: counterexample to the stronger version, not a prize claim.**
For the original distinct-pair theorem, see Kra, Moreira, Richter and Robertson,
[A proof of Erdős’s B+B+t conjecture](https://arxiv.org/abs/2206.12377),
Theorem 1.2(i). The authors note that distinctness is necessary.

[Proof.lean](Proof.lean) formalizes a quantitative witness. Take the union
of the half-open integer intervals [3q, 5q) for q a power of four:

* **prefix_bound:** at least N/6 of the first N natural numbers belong to
  the union when N ≥ 5. Take the largest q with 5q ≤ N and count the q-block
  plus the part of the next block below N.
* **diagonal_bound:** if b and 2b+t both belong, then b < 5|t|.
  For |t| < q the shifted double of any point in the q-block lands in the gap.
* **no_unrestricted:** an infinite subset of the union cannot have every
  pair sum, including repeats, land back in the union after one integer shift.

The [independent statement](../../Verification/P000532.lean) combines these
bounds without referring to the block construction in its type.
This Lean formalization was developed with OpenAI Codex assistance.
No upstream formalization of the positive theorem is included.
