# JSP-000661 (Erdős Problem #804) — Local-to-Global Graph Independence Numbers in Lean 4

Clean-room, kernel-verified Lean `v4.31.0` formalization of the complete resolution of **Erdős Problem #804** (`JSP-000661`), originally posed by Paul Erdős and András Hajnal (1991) and solved by **Noga Alon and Benny Sudakov** (2007).

## Mathematical Statement

For positive integers $m, n$, let $f(m, n)$ be the largest integer $k$ such that every graph $G$ on $n$ vertices in which every $m$-vertex induced subgraph contains an independent set of size at least $\lceil \log n \rceil$ must itself contain an independent set of size at least $k$.

Erdős and Hajnal [Er91] asked to estimate $f(m, n)$, and specifically whether:
1. $f(\lfloor (\log n)^2 \rfloor, n) \ge n^{1/2 - o(1)}$, and
2. $f(\lfloor (\log n)^3 \rfloor, n) \gg (\log n)^3$.

Alon and Sudakov [AlSu07] answered **both questions in the negative**, establishing:
$$\frac{(\log n)^2}{\log \log n} \ll f(\lfloor (\log n)^2 \rfloor, n) \ll (\log n)^2, \qquad f(\lfloor (\log n)^3 \rfloor, n) \asymp \frac{(\log n)^2}{\log \log n}.$$

## Formalized Target Theorems

All target theorems are exported in `Jsp000661.Main` (re-exported by root `Jsp000661`):

- `Erdos804.erdos_804_alon_sudakov`: explicit constants $c_2 = \frac{1}{30}$, $C_2 = 5001$, $c_3 = \frac{1}{30}$, $C_3 = 41$ giving the full two-sided Alon–Sudakov asymptotic bounds for both $m = \lfloor (\log n)^2 \rfloor$ and $m = \lfloor (\log n)^3 \rfloor$.
- `Erdos804.erdos_804_part_i`: disproof of $\forall \varepsilon > 0,\; \forall^{\infty} n,\; n^{1/2 - \varepsilon} \le f(\lfloor (\log n)^2 \rfloor, n)$.
- `Erdos804.erdos_804_part_ii`: disproof of $\exists c > 0,\; \forall^{\infty} n,\; c (\log n)^3 \le f(\lfloor (\log n)^3 \rfloor, n)$.

## Architecture

- [`Jsp000661/Defs.lean`](Jsp000661/Defs.lean): `HasLocalIndependence`, `f m n`, and monotonicity criteria `le_f_of_forall` / `f_le_of_exists`.
- [`Jsp000661/LowerBound.lean`](Jsp000661/LowerBound.lean): Alon–Sudakov Theorem 2.2 via exact binomial double-counting (`step_indep_split` and `iter_indep_split`), avoiding Stirling's formula entirely.
- [`Jsp000661/RandomGraph.lean`](Jsp000661/RandomGraph.lean): completely elementary, `MeasureTheory`-free exact finite product probability weight `probWeight U p A` for $G(n, p)$ over `U.powerset`, with total weight $= 1$, disjoint-edge factorization, exact marginalization, pairwise-disjoint star-hitting product formula, and edge-count upper-tail bounds.
- [`Jsp000661/UpperBound1.lean`](Jsp000661/UpperBound1.lean): self-contained Turán/Caro–Wei independence bound (`turan_indep_exists`) and finite $G(n, p)$ probabilistic existence (`exists_graph_turan_regime`, Alon–Sudakov Theorem 2.3).
- [`Jsp000661/UpperBound2.lean`](Jsp000661/UpperBound2.lean): canonical greedy maximal independent set (`greedyIS`), exact local-dependence Markov factorization (`greedyIS_eq_iff_inter_incEdges`), iterative greedy exposure (`noIndepProb_le_pow`, Alon–Sudakov Lemma 3.1), and `exists_graph_greedy_regime` (Alon–Sudakov Theorem 2.4 Part 1).
- [`Jsp000661/Main.lean`](Jsp000661/Main.lean): explicit finite-threshold verification for $\log n \ge 10000$ and proofs of `erdos_804_alon_sudakov`, `erdos_804_part_i`, and `erdos_804_part_ii`.
- [`Jsp000661/Audit.lean`](Jsp000661/Audit.lean): `#print axioms` verification.

## Verification

- **Toolchain:** `leanprover/lean4:v4.31.0` with official `mathlib` `v4.31.0` only.
- **Command:** `lake build && lake env lean Jsp000661/Audit.lean`
- **Axioms:** strictly standard `[propext, Classical.choice, Quot.sound]`; zero `sorry`, `admit`, `native_decide`, or custom axioms.

## Attribution & Disclosure

- **Original problem:** Paul Erdős and András Hajnal, [Er91] *Problems and results in combinatorial analysis and combinatorial number theory*, Graph Theory, Combinatorics, and Applications Vol. 1 (1991), 397–406.
- **Mathematical proof:** Noga Alon and Benny Sudakov, [AlSu07] *On graphs with subgraphs having large independence numbers*, J. Graph Theory 56(2) (2007), 149–157 (arXiv:0706.4099).
- **Lean 4 formalization:** Lluis Eriksson (Independent Researcher, Östersund, Sweden; `editor@airr.science`), developed with transparent AI assistance (Google Antigravity). Code is MIT-licensed; documentation is CC-BY-4.0.
