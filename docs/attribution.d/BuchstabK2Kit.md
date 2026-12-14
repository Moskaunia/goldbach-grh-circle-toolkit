# Attribution for `BuchstabK2Kit`

- **Contributor and license.** `Moskaunia`, Apache-2.0 (`CONTRIBUTING.md:277` — same licence as upstream `CGandGameEngineLearner/goldbach-proofs`). The full copyright and licence notice is kept in the module header, as `CONTRIBUTING.md:279` requires for adapted code; `scripts/to_delivery_fragment.py --drop-header` strips that header when a delivery fragment is cut (`CONTRIBUTING.md:280`).
- **Module.** [BuchstabK2Kit.lean](../../lean/GoldbachCircleToolkit/BuchstabK2Kit.lean) — 618 lines / 29,410 B: a 101-line adapted block plus 26 new declarations (22 theorems, 4 `noncomputable def`s), in the module-local namespace `GoldbachCircleToolkit.BuchstabK2`.
- **Worked example.** [BuchstabK2KitDemo.lean](../../lean/Examples/BuchstabK2KitDemo.lean) — `buchstabK2Demo` instantiates the conditional enclosure at the decimal value `beta_2 = 4.26645`, discharging both hypotheses with `norm_num`.

## Adapted block — explicitly ADAPTED, not an independent rewrite

- **Origin.** The whole `section … namespace ChenSections.EulerGamma … end ChenSections.EulerGamma … end` block (`log_step`, `lowerApprox`, `upperApprox`, `lower_mono`, `upper_anti`, `harmonic_enclosure`, `harmonic_512`, `gamma_bounds`, `exp_gamma_bounds`). It reaches this module through this same repository: it is copied verbatim from [BuchstabSquareKit.lean](../../lean/GoldbachCircleToolkit/BuchstabSquareKit.lean) lines 27–127, whose own attribution traces it to `CGandGameEngineLearner/goldbach-proofs`, `lean/Conjectures/TwinPrimes/ChenTailGrh.lean`, lines 7–107 (see [BuchstabSquareKit.md](./BuchstabSquareKit.md) for the upstream revision `722abc6c`, the byte audit and the licence chain). No upstream notice text is quoted verbatim here for the same reason as there: that block carries no copyright or author header of its own, so the licence obligation is carried by the upstream repo `LICENSE` (Apache-2.0) and by the header of this module.
- **Byte identity.** The block here (lines 42–142) is 101 lines / 4,505 B, `sha256 86f160c5bad849a1229f85a6fed07eb83d74c7d062fd78b2221d5bc30933105b` — the **same hash** as the block in `BuchstabSquareKit.lean`, i.e. byte-identical, LF-normalised (LF is forced by `main_guard.py:273` and `verify.py:221`). Comparing the two modules line by line reports **0 differing lines**.
- **Namespace kept.** `ChenSections.EulerGamma` is preserved so the block stays byte-identical to the precedent module and to upstream and can be diffed line by line. Both modules therefore declare the same `ChenSections.EulerGamma` lemmas; no module in the repository imports both, so the namespace does not clash. Consolidation (making this module `import GoldbachCircleToolkit.BuchstabSquareKit`) was deliberately **not** done: the catalog entry advertises `imports: ["Mathlib"]`, so the block stays self-contained.

## New in this contribution

- 26 declarations in `GoldbachCircleToolkit.BuchstabK2`, all downstream of the adapted `exp_gamma_bounds`:
  - `A2` / `A2_bounds` — `A2 = 8 exp (2 gamma)`, `25.3776 < A2 < 25.378`;
  - two self-contained rational logarithm enclosures `log_16332_bounds` (`log (4083/2500) ∈ (0.4905, 0.4906)`) and `log_9_5_bounds` (`log (9/5) ∈ (0.5877, 0.5879)`), both from `Real.sum_range_le_log_div` / `Real.log_div_le_sum_range_add` (geometric series plus tail term);
  - `sigma2`, `sigma2_at_two`, `bPoly` and its continuity / derivative / two lower bounds;
  - `integrand`, its continuity and derivative, `integrand_deriv_nonpos_A/B`, `integrand_antitoneOn_A/B` (on `[3.2664, 3.6]` and `[3.6, 4]`), four endpoint enclosures;
  - the main theorem `f2_five_bounds`.
- **The main theorem is conditional.** `f2_five_bounds (β : ℝ) (hβ1 : 4.2664 < β) (hβ2 : β < 4.2665)` bounds `(2 / 25) * (∫ s in (β - 1)..4, integrand s)` between `0.539` and `0.631`. `β` plays the second branch point `β₂ = 4.266450`, which the literature (Diamond–Halberstam–Richert 1988, Appendix III p. 345; cf. Li–Liu, arXiv:2501.15033, Lemma 3.1) gives only as a decimal, with **no defining equation**, so it cannot be discharged here and appears as a hypothesis.
- **The proof goes strictly tighter than the statement.** The two-block endpoint enclosure gives `6.962 ≤ ∫ ≤ 7.547`, i.e. `0.55696 < (2/25)∫ < 0.60376`; the statement keeps the wider `0.539 / 0.631` for downstream slack. The naive reading `F = A2 / u²` would give only `0.5252856506`, so the `1/σ₂` branch is load-bearing.
- **Scope.** Only slab 2 of the `kappa = 2` pair is covered (`f₂(5)`). `f₂(6)` and `α₂` need slab 3 of `σ₂` and are out of scope. The change of variable `s = t - 1` is carried out on paper; the Lean statement integrates directly in `s`. Dependencies: `Mathlib` only.
- Axiom footprint: `#print axioms` on `f2_five_bounds` and `A2_bounds` reports `[propext, Classical.choice, Quot.sound]` in the development copy; the module body intentionally carries **no** `#print axioms` (261 modules in the repo, 0 of them keep one). `verify.py` / `scripts/verify_full_mathlib.py --allowed-axioms propext,Classical.choice,Quot.sound` re-establish this at PR time and the output is pasted in the PR body.

## Model and harness (`CONTRIBUTING.md:265` format)

```
生成模型: DeepSeek-V4.1-Flash-1017
Harness: deepseek harness 0.3.0-rc.1
```

- Both Tier-1 modules were built in a standalone Lake project mirroring the pinned CI workspace (`lean-toolchain` `leanprover/lean4:v4.36.0`) through a junction to `lean/`: `lake build Examples.BuchstabK2KitDemo` → exit 0; `lake env lean --json -R lean -o <olean> lean/GoldbachCircleToolkit/BuchstabK2Kit.lean` and the same for the demo → exit 0 with **0 warnings and 0 errors** each (the invocation `scripts/ci_pr_gate.py` uses, so the `[LEAN_COMPILER_WARNING]` gate sees nothing). `lake build` additionally prints the project-wide `imports Mathlib … consider adding module` notice; that one is not specific to this shard — an untouched module (`BuchstabLevelKit`) built in the same project emits it identically.

## PR shard status

1. `lean/GoldbachCircleToolkit/BuchstabK2Kit.lean` — present.
2. `lean/Examples/BuchstabK2KitDemo.lean` — present, and listed in `references` of `docs/catalog.d/BuchstabK2Kit.json`.
3. `docs/catalog.d/BuchstabK2Kit.json` — present (`id` / file name / `import` all `BuchstabK2Kit`).
4. `docs/attribution.d/BuchstabK2Kit.md` — this file.

PR-time checks, all run at `ca5a019` + this shard, with the outputs pasted in the PR body: `python .github/scripts/main_guard.py` (PASS, 2,685 files scanned), `python scripts/check_tool_catalog.py` (PASS, schema_version 1), `python scripts/check_links.py` (0 broken of 4,082 links in 756 files). `verify.py` rebuilds all Tier-1 modules and was therefore not run end to end here; the per-declaration axiom audit above is the substitute, and CI gate G1 re-runs the full tree.
