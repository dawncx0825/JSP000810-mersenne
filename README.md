# The greatest prime factor of a Mersenne number

Xiru An ([@dawncx0825](https://github.com/dawncx0825)) · JSP-000810 · [Erdős Problem 977](https://www.erdosproblems.com/977)

[Paper](paper/main.pdf) · [Typst source](paper/main.typ) · [Lean theorem](lean/JSP810.lean#L17) · [Type and axiom audit](lean/Audit.lean)

The ratio $P(2^n-1)/n$ tends to infinity along the full sequence of natural exponents. Here $P$ denotes the greatest prime divisor. The result is due to C. L. Stewart, *On divisors of Lucas and Lehmer numbers*, Acta Math. 210 (2013), 291–314. This repository gives an argument through the radical of the triple and formalizes it in Lean. The [reference statement](https://github.com/google-deepmind/formal-conjectures/blob/2512c4587496855544953c73874432e58fa3ab6d/FormalConjectures/ErdosProblems/977.lean) is the main theorem, distinct from the variants listed there.

## Proof

* [Orders](lean/JSP810/Orders.lean) bounds the divisor count and groups the prime divisors by the order of two. Under a linear bound on the greatest prime factor, each order accounts for at most a constant times the square root of the exponent.
* [Estimate](lean/JSP810/Estimate.lean) converts this to a bound on the number of prime factors and absorbs the logarithmic term for all sufficiently large exponents.
* [Growth](lean/JSP810/Growth.lean) controls the radical, takes logarithms and turns the contradiction into a limit for every real threshold.
* [JSP810](lean/JSP810.lean) instantiates the proved abc theorem with exponent increment one. The exported theorem has no hypotheses.

## Reproduction

From a fresh checkout with elan and Git installed, run

```sh
cd lean
lake exe cache get
lake build JSP810
lake env lean Audit.lean
```

The [manifest](lean/lake-manifest.json) pins the dependencies. Lean and Mathlib are at v4.36.0. The first build compiles the required OAI modules and may take some time. The audit checks the exact target type and prints

```text
'OAI.NumberTheory.ABC.abc.variants.lt_constant_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos977.erdos_977' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The local check used Lean 4.36.0 directly, with Mathlib's compiled cache and the 507 modules of the abc import closure built from pinned source. Each project module was then compiled in dependency order in a fresh output directory with warnings treated as errors. The proof and audit use no custom axioms or placeholders.

## Sources and authorship

The abc theorem is from [OpenAI's Lean library](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC), via [Mark Vladimir Prizmic's Lean 4.36 port](https://github.com/markprizmic1-source/openai-math-lean436/blob/0a39fb52b8a2f36603dd3e776b2a05e86658d0e1/OAI/NumberTheory/ABC/Main.lean). It is an external dependency. The paper and the Lean development in this repository were prepared by Xiru An with AI assistance from OpenAI Codex.
