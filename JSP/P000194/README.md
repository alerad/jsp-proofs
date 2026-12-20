# JSP-000194 · Ordinary lines with half the points on an axis

**Restricted minimum, not a prize claim.** Among noncollinear sets of 2m real
planar points with at least m on the horizontal axis, the minimum number of
ordinary lines is m for every m ≥ 3. An ordinary line contains exactly two
of the points; its unordered pair of points is its unique identifier.

[Proof.lean](Proof.lean) proves both directions:

* **boroczky** constructs examples, hence an upper bound even without
  the axis restriction. Put aᵢ = (i+1/4)π/m and bₖ = (k+1/2)π/m.
  Place Cᵢ = (sin(2aᵢ), 1)/(2+cos(2aᵢ)) and Dₖ = (−cot bₖ, 0).
  The offsets keep every coordinate finite. For distinct i,j the line
  CᵢCⱼ contains Dₖ exactly when k = i+j modulo m, by factoring the
  determinant. Thus precisely the m pairs CᵢD₂ᵢ are ordinary.
* **baseline_lower** counts mixed pairs. With a points on the axis and
  b off it, each off-axis point loses at most b−1 axis partners to
  other off-axis points. When a ≥ b ≥ 1 this gives b(a−b+1) ≥ a lines.
* **minimum** combines these arguments. The [independent check](../../Verification/P000194.lean)
  spells out the determinant and counting conventions.

This is a Lean formalization of the classical Böröczky construction in
explicit affine coordinates, developed with OpenAI Codex assistance.
See [Tao's description of the Green–Tao result](https://terrytao.wordpress.com/2012/08/24/on-sets-defining-few-ordinary-lines/).
No upstream Lean proof is included. Neither the general sharp lower bound
nor the odd-size case is claimed here.
