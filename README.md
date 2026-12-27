# Robust SPR for ordinary coefficient boxes

> [!NOTE]
> Development and maintenance have moved to [RobustSPR](https://github.com/dgjszy/RobustSPR) (private, access required).

This Lean 4 project formalizes two results for ordinary independent coefficient boxes.

- `SPR.N10.Direct.counterexample` gives B17a's explicit tenth-order rational
  box and its twelve rational squared-frequency tests. The tests exclude every
  nonzero real numerator of degree at most ten.
- `SPR.General.Direct.counterexample` gives a full-width rational, strictly
  Hurwitz monic box in every order at least ten. The original strict
  synthesis proposition fails at each of these orders by
  `SPR.General.Direct.not_P`.
- `SPR.General.Direct.uniformWideSynthesis` gives one strict numerator of
  exact degree `n` for every stable positive ordinary box of order
  `n ≥ 1` with `100000 * lower ≤ upper` at each interior coefficient.
  The leading and constant intervals may vary independently or degenerate.
  The same numerator works for every member and every finite real frequency.

The public declarations are in [Lean/Main.lean](Lean/Main.lean). The
[axiom audit](Lean/Audit.lean) is part of the default build and allows
`propext`, `Classical.choice`, and `Quot.sound`.

```sh
lake exe cache get
lake build
```

The project pins Lean and mathlib to v4.30.0. All proof checks run in Lean.
