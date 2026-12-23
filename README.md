# Twist of the Stellar Frequency Map for Isotropic Lane–Emden Equilibria

Standalone preprint archive and optional Lean 4 algebraic companion for:

> **Max Flanagan**, *Twist of the stellar frequency map for isotropic Lane–Emden equilibria* (16 pages, purely analytic; zero computer-assisted bounds).

## Summary

For compact isotropic Lane–Emden polytropes $f = a_0(e_0 - E)_+^k$ ($1 < k < 7/2$, no central point mass), this paper establishes:
1. **Global frequency diffeomorphism (Theorem 1):** $T_E > 0$, $\Delta_j > 0$, and $\det D(\Omega_r, \Omega_\phi) < 0$ uniformly on the closed occupied domain, with strictly concave circular boundary ($f_c'' < 0$).
2. **Complete $T_L$ dichotomy (Theorem 2):** $T_L(E, 0) < 0$ along the entire radial edge for all $1 < k < 7/2$, alongside sign reversal $T_L > 0$ near the outer circular orbit for all $5/2 \le k < 7/2$.
3. **Channel extrema (Theorem 5):** Classification of all stationary points of $p\Omega_r + q\Omega_\phi$ and finiteness on the vacuum edge.
4. **High-degree linearized response (Theorem 6):** Uniform trace-norm decay $O(\log^3(2+l)/(1+l))$ up to the real axis with explicit Hölder modulus, yielding uniform invertibility of $1 - M_l$ for all sufficiently large degrees $l$.

## Contents

- `manuscript/stellar_twist_manuscript.pdf` & `.tex` — Standalone AMS LaTeX manuscript (16 pp., 0 warnings).
- `referee-guide/REFEREE_GUIDE.pdf` & `.tex` — 3-page Referee Roadmap with visual dependency diagram and top 5 technical checkpoints.
- `lean/StellarTwistBarriers.lean` & `lean/README.md` — Optional Lean 4.32.1 / Mathlib companion machine-checking 21 algebraic, polynomial-positivity, and ODE-barrier lemmas (zero `sorry`s, standard axioms only). None of the proofs depend on computational artifacts.

## Rebuilding

```bash
cd manuscript && pdflatex stellar_twist_manuscript.tex && pdflatex stellar_twist_manuscript.tex
```
