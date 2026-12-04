# Unconditional Disproof of Erdos Problem 640 and Gyarfas's Path-Colour Conjecture

[![CI](https://github.com/shubhamphal/erdos-640/actions/workflows/ci.yml/badge.svg)](https://github.com/shubhamphal/erdos-640/actions/workflows/ci.yml)
[![Palomar Preflight](https://github.com/shubhamphal/erdos-640/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/shubhamphal/erdos-640/actions/workflows/palomar-preflight.yml)
[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

This repository contains a complete, self-contained Lean 4 formalization and companion AMS LaTeX
paper ([`paper/erdos_640.tex`](paper/erdos_640.tex), [`paper/erdos_640.pdf`](paper/erdos_640.pdf))
resolving in the negative both **Erdos Problem 640** (posed by Paul Erdos and Andras Hajnal in
1997; see [erdosproblems.com/640](https://www.erdosproblems.com/640) and
[Discrete Math. 164 (1997), 81--85](https://doi.org/10.1016/S0012-365X(96)00044-1), p. 84) and
**Andras Gyarfas's 1997 Path-Colour Conjecture**
([Electron. J. Combin. 4 (1997), #R8](https://doi.org/10.37236/1293), Conjecture 2; restated as open
in [European J. Combin. 111 (2023), 103695](https://doi.org/10.1016/j.ejc.2023.103695), Question 1.6,
and by Ben Cameron and Alexander Clow in
[arXiv:2506.19100](https://doi.org/10.48550/arXiv.2506.19100), Conjecture 1.1), while affirmatively
resolving **Cameron--Clow Conjecture 7.6** (2025) at fixed path-induced chromatic number $r(G) = 3$
and arbitrarily large odd girth.

## Mathematical Summary

For a finite simple graph $G$, Erdos and Hajnal asked whether for every integer $k \ge 3$ there
exists $f(k)$ such that $\chi(G) \ge f(k)$ forces an odd simple cycle $C$ of $G$ (allowing arbitrary
chords in $G$) whose vertex-induced subgraph satisfies $\chi(G[V(C)]) \ge k$. Independently, Gyarfas
conjectured that bounding $r(G) = \max_P \chi(G[V(P)])$ over all simple paths $P$ in $G$ bounds
$\chi(G)$.

Using a deterministic **antipodal sphere-graded Zykov--Burling tower** $G_M(D, \delta, R)$ over the
$\ell_\infty$ unit sphere $\Sigma^D = \{x \in [-1, 1]^{D+1} : \|x\|_\infty = 1\}$ --- combining a
self-contained finite cubical Tucker--Fan evaluation $\mathrm{scat}(\Sigma^D) = D + 1$ with the
asymmetric compact cover subadditivity inequality
$\mathrm{scat}(Y) \le \sum_{\alpha=1}^m \mathrm{scat}(F_\alpha \cap (-F_\alpha)) + \binom{m}{2}$
(dimension recurrence $d_2 = 0$, $d_{M+1} = M d_M + \binom{M}{2}$, so $d_3 = 1$, $d_4 = 6$,
$d_5 = 30$, $d_6 = 160$) and an inductive low-drift bipartite-core $2$-to-$3$ coloring extension
--- we prove:

1. **Main construction (Theorem 1.1):** For all integers $N \ge 3$, $t \ge 1$, and $g \ge 3$, there
   exists a finite connected simple graph $G$ with $\chi(G) = N$, odd girth strictly greater than
   $g$ (hence triangle-free), and every union of the vertex sets of at most $t$ simple paths
   inducing a $3$-colorable subgraph; in particular, every simple cycle (odd or even) induces a
   $3$-colorable subgraph while some odd cycle attains induced chromatic number $3$.
2. **Disproof and dichotomy for Erdos Problem 640 (Corollary 1.2):** Erdos Problem 640 fails for
   every $k \ge 4$ and holds for $k \ge 3$ if and only if $k = 3$ (with sharp threshold $N = 3$).
3. **Disproof of Gyarfas's Path-Colour Conjecture and proof of Cameron--Clow Conjecture 7.6
   (Corollary 1.3):** Even among connected finite graphs of odd girth strictly greater than any
   $g \ge 3$ with $r(G) = 3$, $\chi(G)$ and $\chi(G) / r(G)$ are unbounded.
4. **Topological kernel, logarithmic finite-order bound, and positive regimes (Theorem 1.4 and
   Proposition 1.6):** Exact closed form $2 d_M = \sum_{j=0}^{M-3} (M - 1)! / j!$ ($M \ge 3$),
   pointwise parity-lossless reduction from odd cycles to paths ($\chi(G) \ge 2 m + 1$),
   depth-first heavy-path bound $\chi(G) \le r(G)(\lfloor \log_2 n \rfloor + 1)$ (sharpening the
   Randerath--Schiermeyer base $8/7$ to $2$) giving
   $\chi(G) \le 2(k - 1)(\lfloor \log_2 n \rfloor + 1) + 2$ whenever no odd cycle spans chromatic
   number $\ge k$, plus $\chi(G) \le \lceil \alpha(G) / t \rceil r$ via Gallai--Milgram and
   $\chi(G) \le (\ell - 1)^{2 \lfloor k / 2 \rfloor - 1}$ for induced-$P_\ell$-free graphs.

## Public Declarations

All proofs live in [`Erdos640.lean`](Erdos640.lean) (`6,204` lines, `4` Mathlib imports, zero
`sorry`, zero custom axioms, depending strictly on `propext`, `Classical.choice`, and `Quot.sound`):

| Declaration | Source line | Role |
| :--- | :--- | :--- |
| `Erdos640.HasHighChromaticOddCycle` | [`Erdos640.lean#L42`](Erdos640.lean#L42) | Odd cycle inducing chromatic number $\ge k$ |
| `Erdos640.IsPathUnion` | [`Erdos640.lean#L47`](Erdos640.lean#L47) | Union of supports of at most $t$ simple paths |
| `Erdos640.HasBoundedMultiPathChromatic` | [`Erdos640.lean#L52`](Erdos640.lean#L52) | Every $t$-path union induces an $r$-colorable subgraph |
| `Erdos640.HasBoundedPathChromatic` | [`Erdos640.lean#L56`](Erdos640.lean#L56) | Every simple path induces an $r$-colorable subgraph |
| `Erdos640.HasOddGirthGt` | [`Erdos640.lean#L60`](Erdos640.lean#L60) | Odd girth strictly greater than $g$ |
| `Erdos640.IsInducedPathFree` | [`Erdos640.lean#L64`](Erdos640.lean#L64) | Absence of induced paths on $\ell$ vertices |
| `Erdos640.categoryDim` | [`Erdos640.lean#L70`](Erdos640.lean#L70) | Category-dimension recurrence $d_M$ |
| `Erdos640.cubical_tucker_fan` | [`Erdos640.lean#L1905`](Erdos640.lean#L1905) | Theorem 1.4(1): finite cubical Tucker--Fan parity theorem |
| `Erdos640.linf_sphere_symm_category` | [`Erdos640.lean#L2167`](Erdos640.lean#L2167) | Theorem 1.4(2): $\mathrm{scat}(\Sigma^D) = D + 1$ |
| `Erdos640.categoryDim_closed_form` | [`Erdos640.lean#L2559`](Erdos640.lean#L2559) | Theorem 1.4(3): $2 d_M = \sum_{j=0}^{M-3} (M - 1)! / j!$ |
| `Erdos640.erdos_640_at_three` | [`Erdos640.lean#L4409`](Erdos640.lean#L4409) | Corollary 1.2(2): positive $k = 3$ case ($N = 3$) |
| `Erdos640.erdos_640_three_threshold_sharp` | [`Erdos640.lean#L4421`](Erdos640.lean#L4421) | Corollary 1.2(2): sharpness of $N = 3$ via $K_2$ |
| `Erdos640.exists_connected_high_chromatic_oddGirth_multiPath_three_colorable` | [`Erdos640.lean#L4486`](Erdos640.lean#L4486) | Theorem 1.1: main connected large-odd-girth construction |
| `Erdos640.not_gyarfas_path_colour_conjecture` | [`Erdos640.lean#L4615`](Erdos640.lean#L4615) | Corollary 1.3(1): disproof of Gyarfas's Path-Colour Conjecture |
| `Erdos640.cameron_clow_unbounded_ratio` | [`Erdos640.lean#L4633`](Erdos640.lean#L4633) | Corollary 1.3(2): Cameron--Clow Conjecture 7.6 at $r(G) = 3$ |
| `Erdos640.erdos_640_false_of_four_le` | [`Erdos640.lean#L4650`](Erdos640.lean#L4650) | Corollary 1.2(1): failure of Erdos Problem 640 for all $k \ge 4$ |
| `Erdos640.not_erdos_640` | [`Erdos640.lean#L4667`](Erdos640.lean#L4667) | Corollary 1.2(1): unconditional disproof of Erdos Problem 640 |
| `Erdos640.erdos_640_iff_eq_three` | [`Erdos640.lean#L4675`](Erdos640.lean#L4675) | Corollary 1.2(2): exact $k = 3$ dichotomy for $k \ge 3$ |
| `Erdos640.highChromaticOddCycle_of_hereditary_path_threshold` | [`Erdos640.lean#L4736`](Erdos640.lean#L4736) | Proposition 1.6(1): pointwise odd-cycle-to-path reduction |
| `Erdos640.chromaticNumber_le_mul_log_of_boundedPathChromatic` | [`Erdos640.lean#L5150`](Erdos640.lean#L5150) | Proposition 1.6(2): $\chi(G) \le r(\lfloor \log_2 n \rfloor + 1)$ |
| `Erdos640.chromaticNumber_le_of_not_hasHighChromaticOddCycle` | [`Erdos640.lean#L5440`](Erdos640.lean#L5440) | Proposition 1.6(2): logarithmic bound without rich odd cycles |
| `Erdos640.chromaticNumber_le_of_indep_and_multiPathChromatic` | [`Erdos640.lean#L5516`](Erdos640.lean#L5516) | Proposition 1.6(3): $\chi(G) \le \lceil a / t \rceil r$ when $\alpha(G) \le a$ |
| `Erdos640.chromaticNumber_le_of_inducedPathFree` | [`Erdos640.lean#L5733`](Erdos640.lean#L5733) | Proposition 1.6(4): $\chi(G) \le (\ell - 1)^{w - 1}$ for induced-$P_\ell$-free graphs |
| `Erdos640.chromaticNumber_le_of_inducedPathFree_and_not_oddCycle` | [`Erdos640.lean#L6111`](Erdos640.lean#L6111) | Proposition 1.6(4): induced-$P_\ell$-free Erdos Problem 640 bound |

## Building and Independent Verification

The toolchain is pinned to `leanprover/lean4:v4.35.0-rc2` with Mathlib `v4.35.0-rc2` (see
[`lean-toolchain`](lean-toolchain) and [`lakefile.toml`](lakefile.toml)).

```bash
lake exe cache get
lake build
./scripts/check-lean-sources.py
./scripts/verify-comparator.sh
bundle exec ruby scripts/validate-formalization.rb formalization.yaml
bundle exec ruby test/validate_formalization_test.rb
```

Independent statement-and-axiom verification is configured in [`comparator.json`](comparator.json)
comparing [`Challenge.lean`](Challenge.lean) against [`Solution.lean`](Solution.lean) with
[`leanprover/comparator`](https://github.com/leanprover/comparator) and Nanoda kernel checking
enabled. Metadata follows [`formalization.yaml`](formalization.yaml) (`v0.4`) for submission via
the [Palomar Registry](https://submit.palomar-registry.org/).

## Repository Layout

- [`Erdos640.lean`](Erdos640.lean): self-contained Lean 4 development (7 definitions, 17 theorems).
- [`Challenge.lean`](Challenge.lean), [`Solution.lean`](Solution.lean), [`comparator.json`](comparator.json): statement-locking harness for `comparator`.
- [`paper/erdos_640.tex`](paper/erdos_640.tex), [`paper/erdos_640.pdf`](paper/erdos_640.pdf): companion AMS mathematical article.
- [`formalization.yaml`](formalization.yaml): Palomar `v0.4` formalization metadata.
- [`scripts/`](scripts/), [`test/`](test/), [`docbuild/`](docbuild/): source, comparator, schema validation, and documentation build configurations.

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the Apache License
2.0 ([`LICENSE`](LICENSE)).
