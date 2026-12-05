# OEIS A307110: Minimax Euclidean Matching Distance Between a Square Grid and Its Quarter-Pi Rotation

This repository provides a complete, self-contained Lean 4 and Mathlib formalization (together
with an accompanying 11-page paper at `paper/oeis_a307110.pdf`) resolving the open minimax
matching distance conjecture recorded in [OEIS A307110](https://oeis.org/A307110) (Hugo Pfoertner,
following a proposal by Rainer Rosenthal, March 28, 2019),
[OEIS A307731](https://oeis.org/A307731) (Hugo Pfoertner, April 25, 2019), and
[OEIS A386241](https://oeis.org/A386241) (Hugo Pfoertner, July 18, 2025; following Wolfgang
Thumser, Klaus Nagel, and Jan Fricke).

## Mathematical Summary

For the integer square lattice $\mathbb{Z}^2 \subset \mathbb{R}^2$, its counter-clockwise rotation
$R_{\pi/4}(k, m) = ((k - m)/\sqrt{2}, (k + m)/\sqrt{2})$ by angle $\pi/4$, and any planar
translation $t \in \mathbb{R}^2$, we determine the exact minimax Euclidean matching distance across
all bijections $P : \mathbb{Z}^2 \to \mathbb{Z}^2$:

1. **Exact minimax constant and universal translation attainment (Theorem 1.1).** For every
   $t \in \mathbb{R}^2$, the set of achievable uniform matching thresholds attains minimum
   $S_2 = \sqrt{5}\sin(\pi/8) = \sqrt{10 - 5\sqrt{2}}/2 = 0.855706168631283\ldots$ (the smaller
   positive root of $8 x^4 - 40 x^2 + 25 = 0$). At $t = 0$, an explicit odd origin-fixing bijection
   satisfies the strict pointwise inequality $\|g - R_{\pi/4}(P(g))\|_2 < S_2$ for all
   $g \in \mathbb{Z}^2$, while for every $t \in \mathbb{R}^2$ and $r < S_2$ neither any injection
   nor any surjection $P : \mathbb{Z}^2 \to \mathbb{Z}^2$ keeps all displacements at most $r$.
2. **Strip bijection, sharp $L_\infty \ge 4$ separation, four-pair repair, and onset at
   $i^2 + j^2 = 40$ (Theorem 1.2).** The `A307110` strip bijection $P_0$ is an odd origin-fixing
   bijection with closed-form two-sided inverse and sharp strict bound
   $S_1 = \cos(\pi/8) = \sqrt{2 + \sqrt{2}}/2$. Any two distinct points violating $S_2$ are
   separated in $L_\infty$ norm by at least $4$ in both grids (sharp in both grids), so all
   four-pair unit-square cyclic repairs are pairwise disjoint in both domain and codomain and yield
   the explicit odd origin-fixing `A307731` bijection $P_{\mathrm{rep}}$ with
   $(P_0^{-1} \circ P_{\mathrm{rep}})^4 = \mathrm{id}_{\mathbb{Z}^2}$, strict bound $S_2$, sharp
   supremum $S_2$, and first violations at $i^2 + j^2 = 40$ for $g = (-6, 2)$ and $g = (6, -2)$.
3. **Closed-form violating-pair phase-space density (Theorem 1.3).** The Lebesgue measure of the
   violating locus in $(-1/2, 1/2)^2$ equals
   $(2 + \sqrt{2} - \sqrt{14 - 4\sqrt{2}})/4 - \frac{5}{2}(2 - \sqrt{2})(\arcsin((2 + \sqrt{2})/(2\sqrt{5})) - \pi/4) = 0.009558400134645\ldots$,
   with modified point fraction $4\mu(\mathcal{B}) = 0.038233600538582\ldots$.
4. **Nibbled Pell-diamond obstruction and rational rotation dichotomy (Theorems 1.4--1.5).** Along
   even-index Pell solutions $p_k^2 - 2 q_k^2 = 1$, boundary-nibbled finite witness sets
   $A_k', B_k' \subset \mathbb{Z}^2$ with $|A_k'| = |B_k'| + 1$ force squared displacement strictly
   above $S_2^2 - 1/(2 p_k)$ at $t_* = (0, 1/\sqrt{2})$ and transfer to every $t \in \mathbb{R}^2$
   by two-dimensional Kronecker density. By contrast, for the rational $(3/5, 4/5)$ Pythagorean
   rotation, the attained minimax threshold is $\sqrt{5}/5$ at $t = (0, 0)$ and $\sqrt{2}/2$ at
   $t = (1/2, 1/2)$.

## Key Declarations in `OeisA307110.lean`

All public declarations live in namespace `OeisA307110` and import only
`Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv` and
`Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus`.

### Public Definitions (`#L43`--`#L161`)

- Grids, metric, and minimax constants:
  `stdGrid` ([`#L43`](OeisA307110.lean#L43)),
  `rotQuarterPiGrid` ([`#L47`](OeisA307110.lean#L47)),
  `planeDist` ([`#L51`](OeisA307110.lean#L51)),
  `symGridG` ([`#L55`](OeisA307110.lean#L55)),
  `symGridH` ([`#L60`](OeisA307110.lean#L60)),
  `stripBound` ([`#L65`](OeisA307110.lean#L65)),
  `minimaxBound` ([`#L69`](OeisA307110.lean#L69)).
- Explicit strip and locally repaired bijections:
  `nearInt` ([`#L73`](OeisA307110.lean#L73)),
  `stripBijection` ([`#L77`](OeisA307110.lean#L77)),
  `stripInverse` ([`#L84`](OeisA307110.lean#L84)),
  `repairQuad` ([`#L92`](OeisA307110.lean#L92)),
  `repairedBijection` ([`#L119`](OeisA307110.lean#L119)),
  `stdRepairedBijection` ([`#L130`](OeisA307110.lean#L130)).
- Phase-space density, Pell sequence, rational rotation, and matching thresholds:
  `phaseDistSq` ([`#L135`](OeisA307110.lean#L135)),
  `badPhaseSlice` ([`#L141`](OeisA307110.lean#L141)),
  `badPairDensity` ([`#L146`](OeisA307110.lean#L146)),
  `pellPair` ([`#L152`](OeisA307110.lean#L152)),
  `pythagoreanGrid` ([`#L157`](OeisA307110.lean#L157)),
  `matchingThresholds` ([`#L161`](OeisA307110.lean#L161)).

### Exported Theorems (`#L381`--`#L7140`)

| Declaration | Location | Paper | Statement |
| --- | --- | --- | --- |
| `stripBound_and_minimaxBound_algebraic` | [`#L381`](OeisA307110.lean#L381) | Section 2.1 | Radical forms, quartic equations, and $S_1^2 < S_2 < S_1$ |
| `symGrid_isometry_rotQuarterPiGrid` | [`#L426`](OeisA307110.lean#L426) | Section 1.1 | Exact isometry between $(G, H)$ and $(\mathbb{Z}^2, R_{\pi/4}(\mathbb{Z}^2))$ |
| `stripBijection_leftInverse_and_bijective` | [`#L649`](OeisA307110.lean#L649) | Theorem 1.2(1) | Closed-form two-sided inverse, bijectivity, and oddness of $P_0$ |
| `stripBijection_strict_upper_and_sharp` | [`#L1076`](OeisA307110.lean#L1076) | Theorem 1.2(1) | Strict pointwise bound and sharp supremum $\cos(\pi/8)$ |
| `violating_pair_linf_separation` | [`#L2346`](OeisA307110.lean#L2346) | Theorem 1.2(2) | Sharp $L_\infty \ge 4$ dual-grid separation and $L_\infty = 4$ witnesses |
| `repairedBijection_bijective_and_symmetries` | [`#L3354`](OeisA307110.lean#L3354) | Theorem 1.2(3) | Bijectivity, odd symmetry, and four-cycle order law of $P_{\mathrm{rep}}$ |
| `repairedBijection_strict_upper_bound` | [`#L3409`](OeisA307110.lean#L3409) | Theorem 1.2(3) | Strict pointwise bound $< \sqrt{5}\sin(\pi/8)$ in symmetric frame |
| `stdRepairedBijection_strict_upper_bound` | [`#L3423`](OeisA307110.lean#L3423) | Theorem 1.1(1) | Odd origin-fixing strict bound $< \sqrt{5}\sin(\pi/8)$ in standard frame |
| `repairedBijection_sharp_supremum` | [`#L3442`](OeisA307110.lean#L3442) | Theorem 1.2(3) | Sharp supremum $\sqrt{5}\sin(\pi/8)$ of $P_{\mathrm{rep}}$ |
| `first_violation_at_norm_sq_forty` | [`#L4438`](OeisA307110.lean#L4438) | Theorem 1.2(4) | Exact onset of violations and repairs at $i^2 + j^2 = 40$ for $\pm(-6, 2)$ |
| `integral_badPhaseSlice_eq_badPairDensity` | [`#L5460`](OeisA307110.lean#L5460) | Theorem 1.3 | Closed-form Lebesgue integral of the violating phase locus |
| `badPairDensity_bounds` | [`#L5988`](OeisA307110.lean#L5988) | Theorem 1.3 | Six-digit rational bounds on $\mu(\mathcal{B})$ and $4\mu(\mathcal{B})$ |
| `nibbled_pell_diamond_finite_lower_bound` | [`#L6440`](OeisA307110.lean#L6440) | Theorem 1.4 | Finite nibbled Pell-diamond Hall obstruction at $t_* = (0, 1/\sqrt{2})$ |
| `universal_lower_bound_injective` | [`#L6796`](OeisA307110.lean#L6796) | Theorem 1.1(2) | Universal sharp lower bound for every injection and translation |
| `universal_lower_bound_surjective` | [`#L6878`](OeisA307110.lean#L6878) | Theorem 1.1(2) | Dual universal sharp lower bound for every surjection and translation |
| `universal_attainment_all_translations` | [`#L6988`](OeisA307110.lean#L6988) | Theorem 1.1 | Bijective attainment of $\sqrt{5}\sin(\pi/8)$ for every $t \in \mathbb{R}^2$ |
| `isLeast_matchingThresholds_rotQuarterPiGrid` | [`#L7104`](OeisA307110.lean#L7104) | Theorem 1.1 | `IsLeast` and exact `sInf` of `matchingThresholds` for every $t$ |
| `oeis_a307110` | [`#L7116`](OeisA307110.lean#L7116) | Theorem 1.1 | Combined three-part minimax resolution of A307110, A307731, and A386241 |
| `pythagoreanGrid_translation_sensitivity` | [`#L7140`](OeisA307110.lean#L7140) | Theorem 1.5 | Rational $(3/5, 4/5)$ dichotomy: $\sqrt{5}/5$ vs. $\sqrt{2}/2$ |

Every exported theorem uses only the standard axioms `propext`, `Classical.choice`, and
`Quot.sound`, with zero `sorry`, zero custom axioms, and zero `maxHeartbeats` overrides.

## Repository Layout

- `OeisA307110.lean` -- standalone Lean 4 entry point (19 public definitions and 19 exported
  theorems).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- standalone specification and official
  Lean `comparator` configuration (`enable_nanoda: true`) across all 19 exported theorems.
- `paper/oeis_a307110.tex`, `paper/oeis_a307110.pdf` -- self-contained 11-page AMS paper aligned
  1-to-1 with `OeisA307110.lean`.
- `formalization.yaml` -- Palomar Registry (`v0.4`) metadata manifest
  (<https://submit.palomar-registry.org/>).
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `docbuild/` -- pinned
  `leanprover/lean4:v4.35.0-rc2` and Mathlib `v4.35.0-rc2` build and documentation configuration.
- `scripts/`, `test/`, `.github/` -- source hygiene, manifest validator, and CI workflows.

## Building and Verification

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
ruby test/validate_formalization_test.rb
```

To verify kernel-level conformance with [`comparator`](https://github.com/leanprover/comparator):

```bash
lake env comparator comparator.json
```

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the Apache
License, Version 2.0 (`LICENSE`).
