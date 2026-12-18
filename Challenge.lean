module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Topology.MetricSpace.Defs

/-!
# Erdős Problem #90 — Sawin's Lemma 2 Challenge Statement

Unconditional statement of Will Sawin's Lemma 2 (*lattice geometry of unit distances*,
[arXiv:2605.20579](https://arxiv.org/abs/2605.20579), May 2026), matching
`Erdos90.sawin_lattice_reduction` in `FormalConjectures/ErdosProblems/90.lean`
(`google-deepmind/formal-conjectures`) verbatim.

This challenge specification imports stock Mathlib exclusively. The scoped notation `ℝ²`
and definition `unitDistNum` are copied verbatim from
`FormalConjecturesForMathlib/Geometry/2d.lean` and
`FormalConjecturesForMathlib/Geometry/Metric.lean`.
-/

@[expose] public section

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped Finset EuclideanGeometry

/-- The number of pairs of points of a finite set `s` in a metric space that are distance 1 apart.
-/
noncomputable def unitDistNum {X : Type*} [MetricSpace X] (s : Finset X) : ℕ :=
  #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1}

namespace Erdos90
open Finset

/--
**Sawin's Lemma 2: lattice geometry of unit distances** (Sawin, [arXiv:2605.20579](https://arxiv.org/abs/2605.20579)).

Let $d \ge 1$, $R > 1$, and suppose $\Lambda \subset \mathbb{R}^{2d}$ is an additive subgroup
all of whose nonzero vectors have norm at least $\rho > 0$ (so $\Lambda$ is a lattice; Sawin takes
$\rho$ to be the norm of a shortest nonzero vector of $\Lambda$), equipped with an additive
embedding $\pi : \Lambda \to \mathbb{R}^2$. Suppose $S \subseteq \Lambda$ is a finite set of
"matching" vectors satisfying $\|v\| \le 1$ and $\|\pi v\| = 1$ for every $v \in S$. Then there
is a finite point set $U \subset \mathbb{R}^2$ of size $\#U \le (2R/\rho + 1)^{2d}$ whose
unit-distance density is at least $(1 - 1/R)^{2d}\,\#S$, i.e.
$(1-1/R)^{2d}\,\#S\,\#U \le \#\{(u_1, u_2) \in U^2 : |u_1 - u_2| = 1\}$. The right-hand side
counts ordered pairs, so it equals twice `unitDistNum U`.

This pure geometry-of-numbers reduction is the elementary heart of the disproof.
-/
theorem sawin_lattice_reduction
    (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 1 < R)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2*d))))
    (ρ : ℝ) (hρ : 0 < ρ) (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2*d)))‖)
    (π : Λ →+ ℝ²) (hπ : Function.Injective π)
    (S : Finset Λ)
    (hS_norm : ∀ v ∈ S, ‖(v : EuclideanSpace ℝ (Fin (2*d)))‖ ≤ 1)
    (hS_proj : ∀ v ∈ S, ‖π v‖ = 1) :
    ∃ U : Finset ℝ², 0 < U.card ∧ (U.card : ℝ) ≤ (2 * R / ρ + 1) ^ (2*d) ∧
      ((1 : ℝ) - 1/R) ^ (2*d) * (S.card : ℝ) * (U.card : ℝ) ≤
        2 * (unitDistNum U : ℝ) := by
  sorry

end Erdos90
