# External dependency checks (Lean 4.33.0)

These are research checks, not submissions or claims of priority. The root
Lean 4.37.1 studies are independent of this directory. A passing root build
does **not** verify these targets.

From a fresh clone with elan and Git installed, run `bash Replay/run.sh`.
One Lake workspace in .lake/replay builds all four targets, sharing compiled
imports. The first run needs substantial time, memory and disk. Each final
file checks transitive axioms (propext, Classical.choice and Quot.sound only).
Check each target's own status in the Actions summary, not just the root CI.

* [782](P782/Audit782.lean): exactly three positive powerful summands for all
  sufficiently large integers. [Reduction](P782/Exact.lean) and
  [assembly](P782/Complete.lean) address zero coordinates; upstream already
  treats at most three. No claim of an independent analytic proof.
* [704](P704/Audit.lean): the existing ε-dependent result and its consequence
  for every diverging bound, not a fixed bound or counting multiplicity.
* [126](P126/Complete.lean): transport of existing asymmetric ordinal results
  for the triangle and five-clique, distinct from the graph study.
* [205](P205/Complete.lean): transfer of an existing periodic bound to an
  attained maximum. Not an evaluation of the exact optimum.

These adapters were developed with OpenAI Codex assistance. The substantive
upstream proofs belong to their respective authors. See the pinned
[plby/lean-proofs project](https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest)
for authorship, references, original sources and compatibility patches.
The manifest selects the required packages from that revision, including
[FormalPantheon](https://github.com/frenzymath/FormalPantheon/tree/ffbb65c21afc8a36ace67720f1b0df1c63d26bd1)
and [LeanCert](https://github.com/alerad/leancert/tree/7486c107f7c2ce814d0914a5f82f7f157ff8bb57).
Dependency sources are fetched at build time, not republished here.
