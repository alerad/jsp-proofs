# JSP-000205 · Attaining maximal upper density without unit distances

**Partial study, not a prize claim.** [Erdős 232](https://www.erdosproblems.com/232)
asks for estimates, especially an upper bound of 1/4. Ambrus, Csiszárik, Matolcsi,
Varga and Zsámboki [proved 0.2470](https://arxiv.org/abs/2207.14179).
[Our file](Proof.lean) proves attainment and an elementary 1/3 bound, **not**
their estimate or the exact numerical value.

Let F(r) be the supremum of the area fractions inside the open disk of radius
r centered at zero over Borel sets avoiding unit distances. The optimizing set
may change with r. **maximum** gives one Borel set whose upper density equals
limsup F(r), and which maximizes upper density even among Lebesgue-measurable
competitors. The limit superior uses real radii; there is no assertion that a
density limit exists.

* At stage n choose a large radius where F is within 1/(n+1) from below of
  its limsup and a competitor within that much of F. The formal proof combines
  these choices into a single strict threshold. Remove the previous disk
  enlarged by two, losing less than another 1/(n+1) of the new disk.
* Distinct surviving annuli are separated by more than one. Their countable
  union therefore works at every selected radius. For the reverse inequality,
  pass from a Lebesgue competitor to a Borel subset of equal area almost everywhere.
* **uniform**: any strict bound on every individual Borel upper density
  eventually bounds the disk fractions of all Lebesgue competitors simultaneously.
* **third**: three translates of a truncated competitor by the vertices of an
  equilateral unit triangle are disjoint. They fit in a disk of radius r+1;
  the boundary factor (1+1/r)² tends to one.

The [independent check](../../Verification/P000205.lean) states attainment and
the numerical bound directly. Lean development with OpenAI Codex assistance;
no external proof project required.
