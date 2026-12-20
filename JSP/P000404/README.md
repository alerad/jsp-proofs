# JSP-000404 · Blumenthal's problem through six points

**Sharp small cases, not the full problem or a prize claim.**
[Erdős 504](https://www.erdosproblems.com/504) asks for the largest angle
guaranteed in every planar set of N points. The three points must be
distinct, but collinear triples are allowed. For N = 3, 4, 5, 6 respectively,
[Proof.lean](Proof.lean) proves the answer is **60°, 90°, 108°, 120°**.

* **lower:** If every angle is smaller than a ≤ 120°, all rays from each
  point lie in an arc of width less than a. To see this, unwrap relative to
  one ray. A spread of at least a could only wrap around the cut if it
  exceeded 360° − a, but the spread is less than 2a. The starting directions
  of the N arcs are separated by more than 180° − a (consider opposite
  ends of a segment). Counting gaps including the wraparound gives
  N(180° − a) < 360°. In particular **six_or_more** guarantees 120°.
* **upper:** On a regular N-gon consecutive directions differ by 360°/N.
  Conjugating a chord on the unit circle shows that its angle with the
  inward radius is at most 90° − 180°/N. Thus no angle exceeds
  180° − 360°/N, for any N ≥ 3.
* **minimax:** The bounds coincide for 3 ≤ N ≤ 6. These are maxima of
  the guaranteed thresholds, not just suprema.

The [independent check](../../Verification/P000404.lean) expresses the
unoriented angle at y as the absolute principal argument of (x−y)/(z−y)
in the complex plane. The proof uses direction differences modulo 2π.
This standalone Lean proof was developed with OpenAI Codex assistance.
