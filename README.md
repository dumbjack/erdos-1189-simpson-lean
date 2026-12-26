# Simpson's Theorem on Irreducible Covering Sets (Erdős Problem 1189) — Lean 4 Formalization

> **Formalized by Gemini Neon** (AI-assisted formalization)  
> **Maintainer / Author**: 洪浩淼 (Hong Haomiao) (`@dumbjack`, `281856524+dumbjack@users.noreply.github.com`)  
> **Source Benchmark**: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/ErdosProblems/1189.lean`)

## Theorem Statement

This repository provides a complete, self-contained Lean 4 formalization of **Simpson's theorem (1985)** for Erdős Problem 1189 (`Erdos1189.erdos_1189.variants.simpson`):

```lean
theorem erdos_1189.variants.simpson (M : Finset ℕ) (hM : IsIrreducibleCoveringSet M) :
    ∀ n ∈ M, n ≤ 2 ^ (M.card - 1)
```

where:
- `IsCoveringSet M` asserts that every $m \in M$ satisfies $m > 1$ and there exists a residue assignment $a : \mathbb{N} \to \mathbb{Z}$ such that every $z \in \mathbb{Z}$ satisfies $z \equiv a(m) \pmod{m}$ for some $m \in M$.
- `IsIrreducibleCoveringSet M` asserts that $M$ is a covering set and no proper subset $N \subsetneq M$ is a covering set.

## Proof Overview

Following Simpson (1985) and Balister–Bollobás–Morris–Sahasrabudhe–Tiba (2024, Theorem 2.4), the proof in `Solution.lean` establishes the sharper Simpson–Berger–Felzenbaum–Fraenkel inequality for any finite family $S$ of congruence classes covering $\mathbb{Z}$ that contains an essential class $(m_0, a_0)$ (witnessed by an integer $x_0$ covered by no other class in $S$):

$$1 + \sum_{p \mid m_0} v_p(m_0)(p - 1) \le |S|.$$

1. **Strong induction on $m_0$**: For $m_0 > 1$, let $p = \operatorname{minFac}(m_0)$ be the smallest prime factor of $m_0$, and partition $S$ into $S_{\mathrm{cop}} = \{(m, a) \in S : p \nmid m\}$ and $S_r = \{(m, a) \in S : p \mid m,\; a \equiv r \pmod p\}$ for $0 \le r < p$, with $r_0 = a_0 \bmod p$.
2. **Chinese Remainder Theorem step**: For every $r \ne r_0$, Bézout's identity between $M_1 = \prod_{(m,a) \in S_{\mathrm{cop}}} m$ and $p$ produces $y \in \mathbb{Z}$ with $y \equiv x_0 \pmod{M_1}$ and $y \equiv r \pmod p$. No class in $S_{\mathrm{cop}}$ can cover $y$ (otherwise it would cover $x_0$), so $S_r$ must be nonempty, contributing at least $p - 1$ classes.
3. **Descent to $m_0 / p$**: Restricting to the arithmetic progression $z = r_0 + pt$ maps $S_{\mathrm{cop}} \cup S_{r_0}$ to a covering family $S'$ for $t \in \mathbb{Z}$ with essential class $(m_0 / p, (a_0 - r_0)/p)$ and witness $t_0 = (x_0 - r_0)/p$. Applying the induction hypothesis yields $1 + w(m_0 / p) \le |S'| \le |S_{\mathrm{cop}}| + |S_{r_0}|$, and adding the $p - 1$ nonempty fibers $S_r$ ($r \ne r_0$) closes the induction.
4. **Exponential bound**: Since $p \le 2^{p-1}$ for all $p \ge 1$, multiplying over the prime factorization gives $n \le 2^{w(n)} \le 2^{|M| - 1}$.

## Verification Summary

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` — **0 errors, 0 warnings, 0 `sorry`** in `Solution.lean` (457 lines, 4.5s build)
- **Axioms**: `#print axioms Erdos1189.erdos_1189.variants.simpson` — strictly `[propext, Classical.choice, Quot.sound]`
- **Interface Compatibility**: Verified **0 diff** between `Challenge` and `Solution` under `set_option pp.all true` for `Erdos1189.IsCoveringSet`, `Erdos1189.IsIrreducibleCoveringSet`, and `@Erdos1189.erdos_1189.variants.simpson`; `Solution.lean` does not import `Challenge`.

## References

- R. J. Simpson, *Regular coverings of the integers by arithmetic progressions*, Acta Arithmetica **45** (1985), 145–152.
- P. Balister, B. Bollobás, R. Morris, J. Sahasrabudhe, M. Tiba, *The structure and number of Erdős covering systems*, Journal of the European Mathematical Society **26** (2024), 75–109, Theorem 2.4.
- Google DeepMind, [`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures), `FormalConjectures/ErdosProblems/1189.lean`.

## License

Apache License 2.0 (see [`LICENSE`](LICENSE)).
