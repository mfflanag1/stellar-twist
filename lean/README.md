# Lean 4 Companion: `StellarTwistBarriers.lean`

Machine-checked formalization (Lean **4.32.1** + Mathlib `v4.32.1`, **21 theorems**, **0 `sorry`s**, **0 warnings**, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only) of the elementary algebraic, rational, exponential, polynomial positivity, and integrating-factor ODE-barrier cores of:

> M. Flanagan, *Twist of the stellar frequency map for isotropic Lane–Emden equilibria* (`stellar_twist_manuscript.pdf`).

## Coverage Table

| Manuscript section | Lean 4 theorem(s) | What is kernel-checked |
| --- | --- | --- |
| Lemma 3 & Thm 2(a) | `integrating_factor_pos` | Real-analysis integrating-factor positivity (`HasDerivAt`, `StrictMonoOn`, `ContinuousOn`) |
| Section 2, Lemma 3 | `lemma3_X_ode_identity`, `lemma3_X_forcing_pos`, `lemma3_upper_barrier_neg`, `lemma3_pbound_large_w`, `lemma3_p6_bound`, `lemma3_peak_ineq`, `lemma3_third_barrier_large_w` | Exact $X$-ODE algebraic identity, $n<5$ forcing sign, upper barrier $m=3-\frac34 w$, eq. (2.3) denominator bound, $3\cdot 2^{-3/2}e^{5/12} < 13/8$ via `Real.exp_bound`, exact peak inequality $(x-a)/(x\sqrt x) \le 2/(3\sqrt{3a})$, and third barrier for $w\ge 6$ |
| Section 4, Lemma 4 | `lemma4_kappa_bounds`, `lemma4_v1_pos`, `lemma4_P_lower_bound`, `lemma4_L_strict_mono`, `lemma4_L_q0_identity_and_pos`, `lemma4_crossing_poly_pos` | $0<\kappa_c<1$, $v_1>0$, reduction (4.6)→(4.7)→(4.8), exact identity for $L(q_0)$, and strict positivity $\mathcal P_{\text{norm}}>0$ whenever $v_0\le 0$ |
| Section 5, Thm 1 | `sec5_circular_concavity_pos`, `sec5_circular_slope_bounds` | Exact circular curvature lower bound $C>0$ ($f_c''<0$) and slope bounds $0 < S < 1/\sqrt{1+m} < 1$ |
| Section 6, Thm 2 | `thm2b_riemann_and_p6_bound`, `thm2b_outer_circle_poly_neg`, `thm2a_radial_barrier_identity_and_pos`, `thm2_central_limit_pos` | Riemann sum $<6/5$, $e^{3/5}<11/6$, $p(6)<3/4$, negativity of outer-circle reversal polynomial for $n\ge 4, 0<m\le 1/8$, exact radial-edge $\Phi$-barrier identity & forcing positivity, plus arithmetic sanity check $n(40-n)/1260>0$ |
| Section 8, Thm 6 | `thm6_holder_exponent_ledger` | Exact rational arithmetic sanity check for the exponent ledger $h=\lambda^{1/9}\Rightarrow 1/36$ and $\gamma = \frac14\min(1/36, k-1) > 0$ |

*Scope note:* These 21 theorems machine-check the selected algebraic identities, downstream polynomial/rational/exponential inequalities, the abstract integrating-factor principle, and arithmetic ledger checks; the remaining differential derivations ((3.1)–(3.3), (4.1), (4.4)–(4.6), the Section 5 curvature derivative identity, and the Section 6(b) jet derivation) are checked by symbolic algebra in the accompanying Python suite.

## How to Verify Locally

From any Lean `v4.32.1` workspace with Mathlib `v4.32.1`:

```sh
lake env lean StellarTwistBarriers.lean
```

Exit code `0` prints `#print axioms` for all 21 theorems, confirming each uses only `[propext, Classical.choice, Quot.sound]`.
