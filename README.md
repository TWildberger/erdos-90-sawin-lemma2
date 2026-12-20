# Sawin's Lemma 2 — Lattice Geometry of Unit Distances (`Erdos90.sawin_lattice_reduction`)

[![Palomar Registry](https://img.shields.io/badge/Palomar_Registry-PALOMAR--2026--12--20--000032-blue)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000032&version=1)

**Author:** Tyler Wildberger  
**License:** Apache-2.0  
**Toolchain:** `leanprover/lean4:v4.36.0` · Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

Unconditional, `sorry`-free, `native_decide`-free Lean 4 proof of Will Sawin's Lemma 2
([*An explicit lower bound for the unit distance problem*](https://arxiv.org/abs/2605.20579), May 2026),
matching `Erdos90.sawin_lattice_reduction` in
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/90.lean)
(`FormalConjectures/ErdosProblems/90.lean`) verbatim.

## Theorem Statement

```lean
theorem Erdos90.sawin_lattice_reduction
    (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 1 < R)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2*d))))
    (ρ : ℝ) (hρ : 0 < ρ) (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2*d)))‖)
    (π : Λ →+ ℝ²) (hπ : Function.Injective π)
    (S : Finset Λ)
    (hS_norm : ∀ v ∈ S, ‖(v : EuclideanSpace ℝ (Fin (2*d)))‖ ≤ 1)
    (hS_proj : ∀ v ∈ S, ‖π v‖ = 1) :
    ∃ U : Finset ℝ², 0 < U.card ∧ (U.card : ℝ) ≤ (2 * R / ρ + 1) ^ (2*d) ∧
      ((1 : ℝ) - 1/R) ^ (2*d) * (S.card : ℝ) * (U.card : ℝ) ≤
        2 * (unitDistNum U : ℝ)
```

## Proof Architecture (`SawinLemma2.lean`)

Notice that `FormalConjectures` states `sawin_lattice_reduction` for *any* discrete `ℤ`-submodule
$\Lambda \le \mathbb{R}^{2d}$ whose nonzero vectors have Euclidean norm $\ge \rho > 0$ — without
requiring $\Lambda$ to have full rank $2d$ (or finite covolume in $\mathbb{R}^{2d}$), and explicitly
requiring $0 < \#U$. Our proof establishes the statement in full generality without any lattice basis
or quotient fundamental-domain machinery:

1. **Unordered-to-Ordered Unit-Distance Bijection (`two_mul_unitDistNum_eq_card_offDiag`):**
   Identifies `2 * unitDistNum U` with `#{(u₁, u₂) ∈ U.offDiag | dist u₁ u₂ = 1}` via fiberwise
   counting along `Sym2.mk`.
2. **Haar Ball-Packing Bounds (`disjoint_balls_volume_le`, `card_sep_in_ball_le`, `finite_lattice_ball`):**
   Using `Measure.addHaar_ball_of_pos` on `EuclideanSpace ℝ (Fin (2*d))`, proves that any $\rho$-separated
   `Finset` inside an open ball of radius $r > 0$ has cardinality at most $(2r/\rho + 1)^{2d}$. This
   immediately implies finiteness of $F_m = \{v \in \Lambda : \|v\| < m + 1\}$ for every $m \in \mathbb{N}$
   and bounds $\operatorname{vol}(\bigcup_{x \in F_{m+1}} B(x, R)) \ge \#F_{m+1} \cdot \operatorname{vol}(B(0, \min(R, \rho/2)))$.
3. **Finite-Truncation Fubini Averaging & Exponential Contradiction:**
   If `#S = 0`, $U = \{\pi(0)\}$ satisfies all conclusions immediately. For $\#S > 0$, if every
   nonempty $U \subset \mathbb{R}^2$ with $\#U \le (2R/\rho + 1)^{2d}$ had strictly fewer than
   $(1 - 1/R)^{2d} \#S \#U$ ordered unit-distance pairs, finiteness of the integer pair space
   $\{1, \dots, K_{\max}\} \times \{0, \dots, K_{\max}^2\}$ yields a uniform gap $\delta > 0$.
   Integrating open-ball indicator functions over $\mathbb{R}^{2d}$ via `lintegral` forces
   $\#F_{m+1} \ge (1 + c)\#F_m$ ($c > 0$) for every $m \ge 0$, contradicting the polynomial upper
   bound $\#F_{m} \le (2(m+1)/\rho + 1)^{2d}$ at $m = 2d \cdot k$ via the elementary quadratic
   binomial lower bound $(1 + c)^k \ge 1 + kc + \frac{k(k-1)}{2}c^2$.

## Verification

```bash
ruby scripts/validate-formalization.rb
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
lake env leanchecker --fresh Solution
```

`Audit.lean` verifies at compile time that `Erdos90.sawin_lattice_reduction` depends solely on
`[propext, Classical.choice, Quot.sound]` (with zero `sorryAx` and zero `Lean.ofReduceBool`) and that
`Solution.lean` matches the frozen `Challenge.lean` declaration prefix byte-for-byte.
