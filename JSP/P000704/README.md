# JSP-000704 · Density one with arbitrarily slow growth

**Scope: equivalence and countermodel, not a prize claim.**
[Erdős problem 851](https://www.erdosproblems.com/851) asks whether for
each ε in (0,1) one can choose r so that the numbers m = 2^k + n with
at most r distinct primes dividing n have lower density ≥ 1 − ε.
We follow the [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/851.lean)
on naturals, including k = 0 and counting zero's prime factors as an empty
finite set. Price and GPT-5.2 Pro's [solution](https://www.overleaf.com/read/svgbjzpxxppv#4eea7e)
has an [existing Lean formalization](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos851.lean).
We do not include or reprove that analytic input.

[Proof.lean](Proof.lean) proves a reformulation:

* **power_two_iff:** the original assertion is equivalent to natural density
  one when the bound is g(m), **for every** function g tending to infinity.
  The bound applies at m, not at the prefix length.
* **moving_iff:** this works for any increasing family. Each fixed stage
  is eventually included in the moving set. Conversely, if approximation
  fails, choose for each r a bad prefix of length N(r) ≥ r. Put g(m) equal
  to the first r with N(r) ≥ m. This tends to infinity, but on each bad
  prefix g ≤ r, contradicting density one.
* **separation:** omit m whenever 2^r divides m+1. This nested family
  exhausts the naturals. Exactly ⌊N/2^r⌋ numbers below N are omitted.
  Approximation holds but no stage has density one. Thus monotonicity and
  exhaustion alone cannot justify a fixed bound. This is **not** a
  counterexample for powers of two plus almost primes.

[Independent checks](../../Verification/P000704.lean) use set cardinalities.
Developed with OpenAI Codex assistance.
