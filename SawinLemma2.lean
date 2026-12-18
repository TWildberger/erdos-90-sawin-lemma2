module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Sym.Sym2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.Defs

/-!
# Proof of Sawin's Lemma 2 (`Erdos90.sawin_lattice_reduction`)

Proves Will Sawin's Lemma 2 ([arXiv:2605.20579](https://arxiv.org/abs/2605.20579), May 2026) in full
generality for arbitrary discrete `ℤ`-submodules `Λ ≤ ℝ^(2d)` with minimum nonzero Euclidean norm
`≥ ρ > 0`, without requiring `Λ` to have full rank `2d` or finite covolume.
-/

@[expose] public section

set_option autoImplicit false

namespace SawinLemma2Proof

open MeasureTheory MeasureTheory.Measure Metric Finset
open scoped Finset ENNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Verbatim copy of `unitDistNum` from `FormalConjecturesForMathlib/Geometry/Metric.lean`. -/
noncomputable def unitDistNum {X : Type*} [MetricSpace X] (s : Finset X) : ℕ :=
  #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1}

lemma sym2_out_mk_eq {X : Type*} (p : Sym2 X) : Sym2.mk p.out.1 p.out.2 = p := by
  have h : Quot.mk (Sym2.Rel X) p.out = p := Quot.out_eq p
  have hp : (p.out.1, p.out.2) = p.out := Prod.mk.eta
  change Quot.mk (Sym2.Rel X) (p.out.1, p.out.2) = p
  rwa [hp]

lemma dist_sym2_mk_out {X : Type*} [MetricSpace X] (a b : X) :
    dist (Sym2.mk a b).out.1 (Sym2.mk a b).out.2 = dist a b := by
  have h : Sym2.mk (Sym2.mk a b).out.1 (Sym2.mk a b).out.2 = Sym2.mk a b :=
    sym2_out_mk_eq (Sym2.mk a b)
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, dist_comm]

open Classical in
/-- Twice `unitDistNum U` equals the number of ordered off-diagonal unit-distance pairs in `U`. -/
lemma two_mul_unitDistNum_eq_card_offDiag {X : Type*} [MetricSpace X] (U : Finset X) :
    2 * unitDistNum U = (U.offDiag.filter (fun pair : X × X => dist pair.1 pair.2 = 1)).card := by
  set P := U.offDiag.filter (fun pair : X × X => dist pair.1 pair.2 = 1)
  set Q := U.sym2.filter (fun p : Sym2 X => dist p.out.1 p.out.2 = 1)
  have hmaps : ∀ pair ∈ P, Sym2.mk pair.1 pair.2 ∈ Q := by
    intro pair hpair
    obtain ⟨hoff, hd⟩ := Finset.mem_filter.mp hpair
    obtain ⟨h1, h2, _⟩ := Finset.mem_offDiag.mp hoff
    refine Finset.mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨h1, h2⟩, ?_⟩
    simpa [dist_sym2_mk_out] using hd
  have hcard := Finset.card_eq_sum_card_fiberwise
    (f := fun pair : X × X => Sym2.mk pair.1 pair.2) (s := P) (t := Q) hmaps
  have hfiber : ∀ p ∈ Q, ({pair ∈ P | Sym2.mk pair.1 pair.2 = p}).card = 2 := by
    intro p hp
    obtain ⟨hpU, hpd⟩ := Finset.mem_filter.mp hp
    have hp_mk : Sym2.mk p.out.1 p.out.2 = p := sym2_out_mk_eq p
    have houtU : p.out.1 ∈ U ∧ p.out.2 ∈ U := by
      rw [← hp_mk] at hpU
      exact Finset.mk_mem_sym2_iff.mp hpU
    have hne : p.out.1 ≠ p.out.2 := by
      intro heq
      rw [heq, dist_self] at hpd
      norm_num at hpd
    have hset : ({pair ∈ P | Sym2.mk pair.1 pair.2 = p} : Finset (X × X)) =
        {(p.out.1, p.out.2), (p.out.2, p.out.1)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, P, Finset.mem_offDiag, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨_, _, _⟩, _⟩, hmk⟩
        rw [← hp_mk] at hmk
        exact Sym2.eq_iff.mp hmk
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨houtU.1, houtU.2, hne⟩, hpd⟩, hp_mk⟩
        · refine ⟨⟨⟨houtU.2, houtU.1, hne.symm⟩, ?_⟩, ?_⟩
          · rwa [dist_comm]
          · rw [Sym2.eq_swap]
            exact hp_mk
    rw [hset]
    exact Finset.card_pair (fun h => hne (Prod.mk.inj h).1)
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm] at hcard
  exact hcard.symm

/-- Volume of an open Euclidean ball in `ℝ^N` (`N > 0`, `r > 0`) as `r^N * vol(B(0, 1))`. -/
lemma euclidean_volume_ball_of_pos {N : ℕ} (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) =
      ENNReal.ofReal (r ^ N) * volume (ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin N))) x hr,
    finrank_euclideanSpace_fin]

/-- Disjoint open balls of radius `r₀ > 0` centered at a `ρ`-separated `Finset` (`2 * r₀ ≤ ρ`)
inside a set `Ω` satisfy `#T * vol(B(0, r₀)) ≤ vol(Ω)`. -/
lemma disjoint_balls_volume_le {N : ℕ} (hN : 0 < N)
    (T : Finset (EuclideanSpace ℝ (Fin N))) {ρ r₀ : ℝ} (hr₀ : 0 < r₀) (h2r₀ : 2 * r₀ ≤ ρ)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ρ ≤ dist x y)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (hsub : ∀ x ∈ T, ball x r₀ ⊆ Ω) :
    (T.card : ℝ≥0∞) *
        (ENNReal.ofReal (r₀ ^ N) * volume (ball (0 : EuclideanSpace ℝ (Fin N)) 1)) ≤
      volume Ω := by
  have hdisj : Set.PairwiseDisjoint (T : Set (EuclideanSpace ℝ (Fin N))) (fun x => ball x r₀) := by
    intro x hx y hy hxy
    change Disjoint (ball x r₀) (ball y r₀)
    rw [Set.disjoint_left]
    intro z hzx hzy
    rw [mem_ball] at hzx hzy
    have hd : ρ ≤ dist x y := hsep x hx y hy hxy
    have htri : dist x y ≤ dist z x + dist z y := by
      rw [dist_comm z x]
      exact dist_triangle x z y
    linarith
  have hunion_sub : (⋃ x ∈ T, ball x r₀) ⊆ Ω := Set.iUnion₂_subset hsub
  calc
    (T.card : ℝ≥0∞) *
        (ENNReal.ofReal (r₀ ^ N) * volume (ball (0 : EuclideanSpace ℝ (Fin N)) 1))
      = ∑ x ∈ T, volume (ball x r₀) := by
          simp_rw [euclidean_volume_ball_of_pos hN _ hr₀, Finset.sum_const, nsmul_eq_mul]
    _ = volume (⋃ x ∈ T, ball x r₀) :=
          (measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)).symm
    _ ≤ volume Ω := measure_mono hunion_sub

/-- Every `ρ`-separated `Finset` contained in an open ball of radius `r > 0` in `ℝ^N` has
cardinality at most `(2 * r / ρ + 1) ^ N`. -/
lemma card_sep_in_ball_le {N : ℕ} (hN : 0 < N)
    (T : Finset (EuclideanSpace ℝ (Fin N))) (w : EuclideanSpace ℝ (Fin N))
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hin : ∀ x ∈ T, w ∈ ball x r)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ρ ≤ dist x y) :
    (T.card : ℝ) ≤ (2 * r / ρ + 1) ^ N := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  set V₁ : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hV₁_pos : 0 < V₁ :=
    measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin N)) zero_lt_one
  have hV₁_lt : V₁ < ⊤ := measure_ball_lt_top
  have hr₀ : 0 < ρ / 2 := by positivity
  have hR_big : 0 < r + ρ / 2 := by positivity
  have hsub : ∀ x ∈ T, ball x (ρ / 2) ⊆ ball w (r + ρ / 2) := by
    intro x hx z hz
    rw [mem_ball] at hz ⊢
    have hwx : dist w x < r := mem_ball.mp (hin x hx)
    have htri : dist z w ≤ dist z x + dist x w := dist_triangle z x w
    rw [dist_comm w x] at hwx
    linarith
  have hvol := disjoint_balls_volume_le hN T hr₀ (by linarith) hsep (ball w (r + ρ / 2)) hsub
  rw [euclidean_volume_ball_of_pos hN w hR_big] at hvol
  have hrhs_lt : ENNReal.ofReal ((r + ρ / 2) ^ N) * V₁ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV₁_lt
  have hreal := (ENNReal.toReal_le_toReal (lt_of_le_of_lt hvol hrhs_lt).ne hrhs_lt.ne).mpr hvol
  have hpow1 : 0 < (ρ / 2) ^ N := pow_pos hr₀ N
  have hpow2 : 0 ≤ (r + ρ / 2) ^ N := pow_nonneg hR_big.le N
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hpow1.le,
    ENNReal.toReal_ofReal hpow2] at hreal
  have hV₁_rpos : 0 < V₁.toReal := ENNReal.toReal_pos hV₁_pos.ne' hV₁_lt.ne
  have hle1 : (T.card : ℝ) * (ρ / 2) ^ N ≤ (r + ρ / 2) ^ N :=
    le_of_mul_le_mul_right (by simpa [mul_assoc] using hreal) hV₁_rpos
  have hle2 : (T.card : ℝ) ≤ (r + ρ / 2) ^ N / (ρ / 2) ^ N :=
    (le_div_iff₀ hpow1).mpr hle1
  have hratio : (r + ρ / 2) ^ N / (ρ / 2) ^ N = (2 * r / ρ + 1) ^ N := by
    rw [← div_pow]
    congr 1
    field_simp [hρ.ne']
  rwa [hratio] at hle2

/-- Any discrete `ℤ`-submodule `Λ ≤ ℝ^N` with minimum nonzero norm `≥ ρ > 0` intersects every
open ball `B(0, M)` (`M > 0`) in a finite set. -/
lemma finite_lattice_ball {N : ℕ} (hN : 0 < N)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin N)))
    {ρ : ℝ} (hρ : 0 < ρ)
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin N))‖)
    {M : ℝ} (hM : 0 < M) :
    {v : Λ | ‖(v : EuclideanSpace ℝ (Fin N))‖ < M}.Finite := by
  open Classical in
  by_contra hinf
  rw [Set.not_finite] at hinf
  set K := Nat.floor ((2 * M / ρ + 1) ^ N) + 1
  obtain ⟨F, hF_sub, hF_card⟩ := hinf.exists_subset_card_eq K
  set T := F.image Subtype.val
  have hT_card : T.card = K := by
    rw [Finset.card_image_of_injective F Subtype.val_injective, hF_card]
  have hin : ∀ x ∈ T, (0 : EuclideanSpace ℝ (Fin N)) ∈ ball x M := by
    intro x hx
    obtain ⟨v, hvF, rfl⟩ := Finset.mem_image.mp hx
    have hvM : ‖(v : EuclideanSpace ℝ (Fin N))‖ < M := hF_sub hvF
    simpa [mem_ball, dist_zero_left] using hvM
  have hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ρ ≤ dist x y := by
    intro x hx y hy hxy
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
    have huv : u - v ≠ 0 := sub_ne_zero.mpr (fun h => hxy (congrArg Subtype.val h))
    have hnorm := hΛ (u - v) huv
    simpa [dist_eq_norm] using hnorm
  have hbound := card_sep_in_ball_le hN T 0 hM hρ hin hsep
  rw [hT_card] at hbound
  have hlt : (2 * M / ρ + 1) ^ N < (K : ℝ) := by
    simpa [K] using Nat.lt_floor_add_one ((2 * M / ρ + 1) ^ N)
  linarith

/-- Quadratic binomial lower bound `(1 + c)^k ≥ 1 + k c + k(k - 1)/2 * c^2` for `c ≥ 0`. -/
lemma quadratic_binom_le_pow {c : ℝ} (hc : 0 ≤ c) :
    ∀ k : ℕ, 1 + (k : ℝ) * c + ((k : ℝ) * ((k : ℝ) - 1) / 2) * c ^ 2 ≤ (1 + c) ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := quadratic_binom_le_pow hc k
      have hmul : (1 + (k : ℝ) * c + ((k : ℝ) * ((k : ℝ) - 1) / 2) * c ^ 2) * (1 + c) ≤
          (1 + c) ^ (k + 1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (by linarith)
      have hnonneg : 0 ≤ ((k : ℝ) * ((k : ℝ) - 1) / 2) * c ^ 3 := by
        refine mul_nonneg ?_ (pow_nonneg hc 3)
        rcases k with _ | k'
        · simp
        · push_cast
          have hk' : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg k'
          have hk1 : (0 : ℝ) ≤ (k' : ℝ) + 1 := by linarith
          have hsub : (k' : ℝ) + 1 - 1 = (k' : ℝ) := by ring
          rw [hsub]
          exact div_nonneg (mul_nonneg hk1 hk') (by norm_num)
      push_cast
      linarith

/-- Complete proof of `Erdos90.sawin_lattice_reduction`. -/
theorem sawin_lattice_reduction
    (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 1 < R)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2*d))))
    (ρ : ℝ) (hρ : 0 < ρ) (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2*d)))‖)
    (π : Λ →+ Plane) (hπ : Function.Injective π)
    (S : Finset Λ)
    (hS_norm : ∀ v ∈ S, ‖(v : EuclideanSpace ℝ (Fin (2*d)))‖ ≤ 1)
    (hS_proj : ∀ v ∈ S, ‖π v‖ = 1) :
    ∃ U : Finset Plane, 0 < U.card ∧ (U.card : ℝ) ≤ (2 * R / ρ + 1) ^ (2*d) ∧
      ((1 : ℝ) - 1/R) ^ (2*d) * (S.card : ℝ) * (U.card : ℝ) ≤
        2 * (unitDistNum U : ℝ) := by
  open Classical in
  have hN : 0 < 2 * d := by omega
  have : Nonempty (Fin (2 * d)) := Fin.pos_iff_nonempty.mp hN
  have hR_pos : 0 < R := by linarith
  have hR1_pos : 0 < R - 1 := by linarith
  have hbase_ge_one : (1 : ℝ) ≤ (2 * R / ρ + 1) ^ (2 * d) := by
    have h1 : (1 : ℝ) ≤ 2 * R / ρ + 1 := by
      have : 0 ≤ 2 * R / ρ := by positivity
      linarith
    exact one_le_pow₀ h1
  -- Trivial case: S is empty
  rcases Nat.eq_zero_or_pos S.card with hS0 | hS_pos
  · refine ⟨{π 0}, by simp, by simpa using hbase_ge_one, ?_⟩
    rw [hS0]
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    positivity
  -- Nontrivial case: 0 < S.card; proceed by contradiction
  by_contra h_none
  push Not at h_none
  set α : ℝ := ((1 : ℝ) - 1 / R) ^ (2 * d)
  have hα_pos : 0 < α := by
    refine pow_pos ?_ (2 * d)
    rw [sub_pos, div_lt_one hR_pos]
    exact hR
  have hαR : α * R ^ (2 * d) = (R - 1) ^ (2 * d) := by
    dsimp only [α]
    rw [← mul_pow]
    congr 1
    field_simp [hR_pos.ne']
  -- Helper: pairwise distance >= ρ in Λ
  have hΛ_sep : ∀ x y : Λ,
      (x : EuclideanSpace ℝ (Fin (2 * d))) ≠ (y : EuclideanSpace ℝ (Fin (2 * d))) →
      ρ ≤ dist (x : EuclideanSpace ℝ (Fin (2 * d))) (y : EuclideanSpace ℝ (Fin (2 * d))) := by
    intro x y hxy
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr (fun h => hxy (congrArg Subtype.val h))
    simpa [dist_eq_norm] using hΛ (x - y) hsub
  -- Construct uniform gap δ > 0 across all integer pairs (a, b) with 1 ≤ a ≤ K_max, b ≤ a^2
  set K_max : ℕ := Nat.floor ((2 * R / ρ + 1) ^ (2 * d)) + 1
  set Pairs : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 K_max) ×ˢ (Finset.range (K_max * K_max + 1))).filter
      (fun ab => (ab.2 : ℝ) < α * (S.card : ℝ) * (ab.1 : ℝ))
  have hPairs_mem : ∀ U : Finset Plane, 0 < U.card → (U.card : ℝ) ≤ (2 * R / ρ + 1) ^ (2 * d) →
      (U.card, 2 * unitDistNum U) ∈ Pairs := by
    intro U hU_pos hU_le
    have hlt := h_none U hU_pos hU_le
    have hU_le_K : U.card ≤ K_max := by
      have : (U.card : ℝ) < (K_max : ℝ) :=
        lt_of_le_of_lt hU_le
          (by simpa [K_max] using Nat.lt_floor_add_one ((2 * R / ρ + 1) ^ (2 * d)))
      exact Nat.le_of_lt (by exact_mod_cast this)
    have h2u_le : 2 * unitDistNum U ≤ K_max * K_max := by
      rw [two_mul_unitDistNum_eq_card_offDiag]
      have hoff_sub : U.offDiag ⊆ U ×ˢ U := fun _ hx =>
        Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp hx).1, (Finset.mem_offDiag.mp hx).2.1⟩
      calc
        (U.offDiag.filter (fun pair : Plane × Plane => dist pair.1 pair.2 = 1)).card
          ≤ U.offDiag.card := Finset.card_filter_le _ _
        _ ≤ (U ×ˢ U).card := Finset.card_le_card hoff_sub
        _ = U.card * U.card := Finset.card_product U U
        _ ≤ K_max * K_max := Nat.mul_le_mul hU_le_K hU_le_K
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨hU_pos, hU_le_K⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le h2u_le)
    · exact_mod_cast hlt
  have hPairs_ne : Pairs.Nonempty :=
    ⟨(1, 2 * unitDistNum ({π 0} : Finset Plane)),
      by simpa using hPairs_mem {π 0} (by simp) (by simpa using hbase_ge_one)⟩
  set δ : ℝ := Pairs.inf' hPairs_ne (fun ab => α * (S.card : ℝ) * (ab.1 : ℝ) - (ab.2 : ℝ))
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro ab hab
    have h := (Finset.mem_filter.mp hab).2
    linarith
  have hδ_gap : ∀ U : Finset Plane, 0 < U.card → (U.card : ℝ) ≤ (2 * R / ρ + 1) ^ (2 * d) →
      2 * (unitDistNum U : ℝ) + δ ≤ α * (S.card : ℝ) * (U.card : ℝ) := by
    intro U hU_pos hU_le
    have hmem := hPairs_mem U hU_pos hU_le
    have hle := Finset.inf'_le (fun ab => α * (S.card : ℝ) * (ab.1 : ℝ) - (ab.2 : ℝ)) hmem
    change δ ≤ α * (S.card : ℝ) * (U.card : ℝ) - ((2 * unitDistNum U : ℕ) : ℝ) at hle
    push_cast at hle
    linarith
  -- Truncated finite lattice balls F m = {v : Λ | ‖v‖ < m + 1} for m : ℕ
  let F : ℕ → Finset Λ := fun m =>
    (finite_lattice_ball hN Λ hρ hΛ (by positivity : (0 : ℝ) < (m + 1 : ℝ))).toFinset
  have hmem_F : ∀ (m : ℕ) (v : Λ),
      v ∈ F m ↔ ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖ < (m + 1 : ℝ) := by
    intro m v
    simp [F]
  have h0_mem_F0 : (0 : Λ) ∈ F 0 := by
    rw [hmem_F]
    simp
  have hF0_pos : (1 : ℝ) ≤ ((F 0).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, h0_mem_F0⟩
  have hF_mono : ∀ m : ℕ, F m ⊆ F (m + 1) := by
    intro m v hv
    rw [hmem_F] at hv ⊢
    push_cast
    linarith
  set r₀ : ℝ := min R (ρ / 2)
  have hr₀_pos : 0 < r₀ := lt_min hR_pos (by positivity)
  set V₁ : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin (2 * d))) 1)
  have hV₁_pos : 0 < V₁ :=
    measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin (2 * d))) zero_lt_one
  have hV₁_lt : V₁ < ⊤ := measure_ball_lt_top
  have hV₁_rpos : 0 < V₁.toReal := ENNReal.toReal_pos hV₁_pos.ne' hV₁_lt.ne
  set c : ℝ := δ * r₀ ^ (2 * d) / (α * (S.card : ℝ) * R ^ (2 * d))
  have hc_pos : 0 < c := by
    have hSc : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_pos
    positivity
  -- Step growth lemma: (1 + c) * #(F m) ≤ #(F (m + 1)) for all m : ℕ
  have hstep : ∀ m : ℕ, (1 + c) * ((F m).card : ℝ) ≤ ((F (m + 1)).card : ℝ) := by
    intro m
    set Fm : Finset Λ := F m
    set Fm1 : Finset Λ := F (m + 1)
    set Ω : Set (EuclideanSpace ℝ (Fin (2 * d))) :=
      ⋃ v ∈ Fm1, ball (v : EuclideanSpace ℝ (Fin (2 * d))) R
    have hΩ_meas : MeasurableSet Ω :=
      MeasurableSet.biUnion Fm1.countable_toSet (fun _ _ => measurableSet_ball)
    -- Lower bound on volume Ω via disjoint balls of radius r₀ = min(R, ρ/2)
    have hΩ_vol : ((Fm1.card : ℝ≥0∞) * (ENNReal.ofReal (r₀ ^ (2 * d)) * V₁)) ≤ volume Ω := by
      set T1 := Fm1.image Subtype.val
      have hT1_card : T1.card = Fm1.card :=
        Finset.card_image_of_injective Fm1 Subtype.val_injective
      have hT1_sep : ∀ x ∈ T1, ∀ y ∈ T1, x ≠ y → ρ ≤ dist x y := by
        intro x hx y hy hxy
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
        exact hΛ_sep u v hxy
      have hT1_sub : ∀ x ∈ T1, ball x r₀ ⊆ Ω := by
        intro x hx z hz
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        exact Set.mem_biUnion hu (ball_subset_ball (min_le_left R (ρ / 2)) hz)
      have h2r₀ : 2 * r₀ ≤ ρ := by
        have : r₀ ≤ ρ / 2 := min_le_right R (ρ / 2)
        linarith
      have h := disjoint_balls_volume_le hN T1 hr₀_pos h2r₀ hT1_sep Ω hT1_sub
      rwa [hT1_card] at h
    -- Indicator functions on ℝ^(2d)
    let g₁ : EuclideanSpace ℝ (Fin (2 * d)) → ℝ≥0∞ := fun w =>
      ∑ x ∈ Fm,
        (ball (x : EuclideanSpace ℝ (Fin (2 * d))) (R - 1)).indicator
          (fun _ => ENNReal.ofReal (S.card : ℝ)) w
    let g₂ : EuclideanSpace ℝ (Fin (2 * d)) → ℝ≥0∞ :=
      fun w => Ω.indicator (fun _ => ENNReal.ofReal δ) w
    let g₃ : EuclideanSpace ℝ (Fin (2 * d)) → ℝ≥0∞ := fun w =>
      ∑ x ∈ Fm1,
        (ball (x : EuclideanSpace ℝ (Fin (2 * d))) R).indicator
          (fun _ => ENNReal.ofReal (α * (S.card : ℝ))) w
    -- Helper evaluating finite sums of ball indicators at w
    have hsum_ind : ∀ (A : Finset Λ) (rad val : ℝ), 0 ≤ val →
        ∀ w : EuclideanSpace ℝ (Fin (2 * d)),
        (∑ x ∈ A,
            (ball (x : EuclideanSpace ℝ (Fin (2 * d))) rad).indicator
              (fun _ => ENNReal.ofReal val) w) =
          ENNReal.ofReal
            (val * ((A.filter (fun x : Λ =>
              w ∈ ball (x : EuclideanSpace ℝ (Fin (2 * d))) rad)).card : ℝ)) := by
      intro A rad val hval w
      have hpoint : ∀ x ∈ A,
          (ball (x : EuclideanSpace ℝ (Fin (2 * d))) rad).indicator
              (fun _ => ENNReal.ofReal val) w =
            if w ∈ ball (x : EuclideanSpace ℝ (Fin (2 * d))) rad
            then ENNReal.ofReal val else 0 :=
        fun x _ =>
          Set.indicator_apply (ball (x : EuclideanSpace ℝ (Fin (2 * d))) rad)
            (fun _ => ENNReal.ofReal val) w
      rw [Finset.sum_congr rfl hpoint, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul' hval, mul_comm]
    -- Pointwise inequality g₁ w + g₂ w ≤ g₃ w for all w
    have hpw : ∀ w : EuclideanSpace ℝ (Fin (2 * d)), g₁ w + g₂ w ≤ g₃ w := by
      intro w
      by_cases hw : w ∈ Ω
      · set Bw : Finset Λ :=
          Fm1.filter (fun x : Λ => w ∈ ball (x : EuclideanSpace ℝ (Fin (2 * d))) R)
        set Iw : Finset Λ :=
          Fm.filter (fun x : Λ => w ∈ ball (x : EuclideanSpace ℝ (Fin (2 * d))) (R - 1))
        set Uw : Finset Plane := Bw.image π
        have hUw_card : Uw.card = Bw.card := Finset.card_image_of_injective Bw hπ
        have hBw_ne : Bw.Nonempty := by
          obtain ⟨v, hv_rest⟩ := Set.mem_iUnion.mp hw
          obtain ⟨hvFm1, hvw⟩ := Set.mem_iUnion.mp hv_rest
          exact ⟨v, Finset.mem_filter.mpr ⟨hvFm1, hvw⟩⟩
        have hUw_pos : 0 < Uw.card := by
          rw [hUw_card]
          exact Finset.card_pos.mpr hBw_ne
        -- Upper bound Uw.card ≤ (2 * R / ρ + 1) ^ (2 * d)
        have hUw_le : (Uw.card : ℝ) ≤ (2 * R / ρ + 1) ^ (2 * d) := by
          set Tw := Bw.image Subtype.val
          have hTw_card : Tw.card = Uw.card := by
            rw [hUw_card]
            exact Finset.card_image_of_injective Bw Subtype.val_injective
          have hTw_in : ∀ x ∈ Tw, w ∈ ball x R := by
            intro x hx
            obtain ⟨u, huBw, rfl⟩ := Finset.mem_image.mp hx
            exact (Finset.mem_filter.mp huBw).2
          have hTw_sep : ∀ x ∈ Tw, ∀ y ∈ Tw, x ≠ y → ρ ≤ dist x y := by
            intro x hx y hy hxy
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
            exact hΛ_sep u v hxy
          rw [← hTw_card]
          exact card_sep_in_ball_le hN Tw w hR_pos hρ hTw_in hTw_sep
        -- Unit-distance injection Iw ×ˢ S ↪ ordered unit-distance pairs of Uw
        have hunit_lb : S.card * Iw.card ≤ 2 * unitDistNum Uw := by
          rw [two_mul_unitDistNum_eq_card_offDiag]
          set Φ : Λ × Λ → Plane × Plane := fun xv => (π xv.1, π (xv.1 + xv.2))
          have hΦ_mem : ∀ xv ∈ Iw ×ˢ S,
              Φ xv ∈ Uw.offDiag.filter (fun p : Plane × Plane => dist p.1 p.2 = 1) := by
            rintro ⟨x, v⟩ hxv
            obtain ⟨hxIw, hvS⟩ := Finset.mem_product.mp hxv
            obtain ⟨hxFm, hwx⟩ := Finset.mem_filter.mp hxIw
            have hxBw : x ∈ Bw := Finset.mem_filter.mpr
              ⟨hF_mono m hxFm, ball_subset_ball (by linarith) hwx⟩
            have hxvFm1 : x + v ∈ Fm1 := by
              rw [hmem_F] at hxFm ⊢
              have hv1 : ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖ ≤ 1 := hS_norm v hvS
              have htri :
                  ‖(x : EuclideanSpace ℝ (Fin (2 * d))) +
                    (v : EuclideanSpace ℝ (Fin (2 * d)))‖ ≤
                    ‖(x : EuclideanSpace ℝ (Fin (2 * d)))‖ +
                      ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖ :=
                norm_add_le _ _
              push_cast at hxFm ⊢
              linarith
            have hxvBw : x + v ∈ Bw := by
              refine Finset.mem_filter.mpr ⟨hxvFm1, ?_⟩
              rw [mem_ball] at hwx ⊢
              have hv1 : ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖ ≤ 1 := hS_norm v hvS
              have htri :
                  dist w ((x + v : Λ) : EuclideanSpace ℝ (Fin (2 * d))) ≤
                    dist w (x : EuclideanSpace ℝ (Fin (2 * d))) +
                      ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖ := by
                simp only [dist_eq_norm, Submodule.coe_add]
                calc
                  ‖w - ((x : EuclideanSpace ℝ (Fin (2 * d))) +
                        (v : EuclideanSpace ℝ (Fin (2 * d))))‖
                    = ‖(w - (x : EuclideanSpace ℝ (Fin (2 * d)))) -
                        (v : EuclideanSpace ℝ (Fin (2 * d)))‖ := by congr 1; abel
                  _ ≤ ‖w - (x : EuclideanSpace ℝ (Fin (2 * d)))‖ +
                        ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖ := norm_sub_le _ _
              linarith
            have hdist1 : dist (π x) (π (x + v)) = 1 := by
              rw [dist_eq_norm, map_add, sub_add_cancel_left, norm_neg]
              exact hS_proj v hvS
            have hne : π x ≠ π (x + v) := by
              intro heq
              rw [heq, dist_self] at hdist1
              norm_num at hdist1
            refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨?_, ?_, hne⟩, hdist1⟩
            · exact Finset.mem_image_of_mem π hxBw
            · exact Finset.mem_image_of_mem π hxvBw
          have hΦ_inj : Set.InjOn Φ ((Iw ×ˢ S : Finset (Λ × Λ)) : Set (Λ × Λ)) := by
            rintro ⟨x₁, v₁⟩ _ ⟨x₂, v₂⟩ _ heq
            obtain ⟨h1, h2⟩ := Prod.mk.inj heq
            have hx : x₁ = x₂ := hπ h1
            subst hx
            have hv : v₁ = v₂ := add_left_cancel (hπ h2)
            subst hv
            rfl
          have hle_card := Finset.card_le_card_of_injOn Φ hΦ_mem hΦ_inj
          simpa [Finset.card_product, mul_comm] using hle_card
        have hgap := hδ_gap Uw hUw_pos hUw_le
        have hunit_lb_r : (S.card : ℝ) * (Iw.card : ℝ) ≤ 2 * (unitDistNum Uw : ℝ) := by
          exact_mod_cast hunit_lb
        have hcomb : (S.card : ℝ) * (Iw.card : ℝ) + δ ≤ α * (S.card : ℝ) * (Bw.card : ℝ) := by
          rw [← hUw_card]
          linarith
        have hg1 : g₁ w = ENNReal.ofReal ((S.card : ℝ) * (Iw.card : ℝ)) :=
          hsum_ind Fm (R - 1) (S.card : ℝ) (Nat.cast_nonneg _) w
        have hg2 : g₂ w = ENNReal.ofReal δ := Set.indicator_of_mem hw _
        have hg3 : g₃ w = ENNReal.ofReal (α * (S.card : ℝ) * (Bw.card : ℝ)) :=
          hsum_ind Fm1 R (α * (S.card : ℝ)) (by positivity) w
        rw [hg1, hg2, hg3, ← ENNReal.ofReal_add (by positivity) hδ_pos.le]
        exact ENNReal.ofReal_le_ofReal hcomb
      · -- w ∉ Ω: both g₁ w = 0 and g₂ w = 0
        have hg2 : g₂ w = 0 := Set.indicator_of_notMem hw _
        have hg1 : g₁ w = 0 := by
          refine Finset.sum_eq_zero (fun x hx => Set.indicator_of_notMem ?_ _)
          intro hwx
          apply hw
          exact Set.mem_biUnion (hF_mono m hx) (ball_subset_ball (by linarith) hwx)
        rw [hg1, hg2, add_zero]
        exact bot_le
    -- Integrate g₁ + g₂ ≤ g₃ with respect to Lebesgue volume on ℝ^(2d)
    have hg1_meas : Measurable g₁ :=
      Finset.measurable_sum Fm (fun _ _ => measurable_const.indicator measurableSet_ball)
    have hlint : ∫⁻ w, (g₁ w + g₂ w) ∂volume ≤ ∫⁻ w, g₃ w ∂volume := lintegral_mono hpw
    rw [lintegral_add_left hg1_meas] at hlint
    have hint1 : ∫⁻ w, g₁ w ∂volume =
        (Fm.card : ℝ≥0∞) *
          (ENNReal.ofReal (S.card : ℝ) * (ENNReal.ofReal ((R - 1) ^ (2 * d)) * V₁)) := by
      dsimp only [g₁]
      rw [lintegral_finsetSum Fm (fun _ _ => measurable_const.indicator measurableSet_ball)]
      have hterm : ∀ x ∈ Fm,
          ∫⁻ w, (ball (x : EuclideanSpace ℝ (Fin (2 * d))) (R - 1)).indicator
              (fun _ => ENNReal.ofReal (S.card : ℝ)) w ∂volume =
            ENNReal.ofReal (S.card : ℝ) * (ENNReal.ofReal ((R - 1) ^ (2 * d)) * V₁) := by
        intro x _
        rw [lintegral_indicator_const measurableSet_ball,
          euclidean_volume_ball_of_pos hN (x : EuclideanSpace ℝ (Fin (2 * d))) hR1_pos]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hint2 : ∫⁻ w, g₂ w ∂volume = ENNReal.ofReal δ * volume Ω :=
      lintegral_indicator_const hΩ_meas _
    have hint3 : ∫⁻ w, g₃ w ∂volume =
        (Fm1.card : ℝ≥0∞) *
          (ENNReal.ofReal (α * (S.card : ℝ)) * (ENNReal.ofReal (R ^ (2 * d)) * V₁)) := by
      dsimp only [g₃]
      rw [lintegral_finsetSum Fm1 (fun _ _ => measurable_const.indicator measurableSet_ball)]
      have hterm : ∀ x ∈ Fm1,
          ∫⁻ w, (ball (x : EuclideanSpace ℝ (Fin (2 * d))) R).indicator
              (fun _ => ENNReal.ofReal (α * (S.card : ℝ))) w ∂volume =
            ENNReal.ofReal (α * (S.card : ℝ)) * (ENNReal.ofReal (R ^ (2 * d)) * V₁) := by
        intro x _
        rw [lintegral_indicator_const measurableSet_ball,
          euclidean_volume_ball_of_pos hN (x : EuclideanSpace ℝ (Fin (2 * d))) hR_pos]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [hint1, hint2, hint3] at hlint
    have hmul_vol :
        ENNReal.ofReal δ * ((Fm1.card : ℝ≥0∞) * (ENNReal.ofReal (r₀ ^ (2 * d)) * V₁)) ≤
          ENNReal.ofReal δ * volume Ω := by
      gcongr
    have hineq_enn :
        (Fm.card : ℝ≥0∞) *
            (ENNReal.ofReal (S.card : ℝ) * (ENNReal.ofReal ((R - 1) ^ (2 * d)) * V₁)) +
          ENNReal.ofReal δ * ((Fm1.card : ℝ≥0∞) * (ENNReal.ofReal (r₀ ^ (2 * d)) * V₁)) ≤
        (Fm1.card : ℝ≥0∞) *
          (ENNReal.ofReal (α * (S.card : ℝ)) * (ENNReal.ofReal (R ^ (2 * d)) * V₁)) :=
      le_trans (add_le_add_right hmul_vol _) hlint
    have hrhs_lt :
        (Fm1.card : ℝ≥0∞) *
          (ENNReal.ofReal (α * (S.card : ℝ)) * (ENNReal.ofReal (R ^ (2 * d)) * V₁)) < ⊤ :=
      ENNReal.mul_lt_top (ENNReal.natCast_lt_top Fm1.card)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV₁_lt))
    have hineq_real :=
      (ENNReal.toReal_le_toReal (lt_of_le_of_lt hineq_enn hrhs_lt).ne hrhs_lt.ne).mpr hineq_enn
    have hlhs1_lt :
        (Fm.card : ℝ≥0∞) *
          (ENNReal.ofReal (S.card : ℝ) * (ENNReal.ofReal ((R - 1) ^ (2 * d)) * V₁)) < ⊤ :=
      ENNReal.mul_lt_top (ENNReal.natCast_lt_top Fm.card)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV₁_lt))
    have hlhs2_lt :
        ENNReal.ofReal δ * ((Fm1.card : ℝ≥0∞) * (ENNReal.ofReal (r₀ ^ (2 * d)) * V₁)) < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (ENNReal.natCast_lt_top Fm1.card)
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV₁_lt))
    rw [ENNReal.toReal_add hlhs1_lt.ne hlhs2_lt.ne] at hineq_real
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (Nat.cast_nonneg _),
      ENNReal.toReal_ofReal (pow_nonneg hR1_pos.le (2 * d)),
      ENNReal.toReal_ofReal hδ_pos.le,
      ENNReal.toReal_ofReal (pow_nonneg hr₀_pos.le (2 * d)),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ α * (S.card : ℝ)),
      ENNReal.toReal_ofReal (pow_nonneg hR_pos.le (2 * d))] at hineq_real
    -- Cancel V₁.toReal > 0
    have hcancelV :
        (Fm.card : ℝ) * (S.card : ℝ) * (R - 1) ^ (2 * d) +
            δ * (Fm1.card : ℝ) * r₀ ^ (2 * d) ≤
          (Fm1.card : ℝ) * (α * (S.card : ℝ)) * R ^ (2 * d) := by
      refine le_of_mul_le_mul_right ?_ hV₁_rpos
      linarith
    -- Rewrite (R - 1)^(2d) = α * R^(2d) and divide by α * S.card * R^(2d) > 0
    rw [← hαR] at hcancelV
    have hD_pos : 0 < α * (S.card : ℝ) * R ^ (2 * d) := by
      have hSc : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_pos
      positivity
    have hdiv : (Fm.card : ℝ) + c * (Fm1.card : ℝ) ≤ (Fm1.card : ℝ) := by
      rw [← sub_nonneg] at hcancelV ⊢
      have hrewrite : (Fm1.card : ℝ) - ((Fm.card : ℝ) + c * (Fm1.card : ℝ)) =
          ((Fm1.card : ℝ) * (α * (S.card : ℝ)) * R ^ (2 * d) -
            ((Fm.card : ℝ) * (S.card : ℝ) * (α * R ^ (2 * d)) +
              δ * (Fm1.card : ℝ) * r₀ ^ (2 * d))) /
            (α * (S.card : ℝ) * R ^ (2 * d)) := by
        dsimp only [c]
        field_simp [hD_pos.ne']
      rw [hrewrite]
      exact div_nonneg hcancelV hD_pos.le
    have hmono_card : ((Fm.card : ℝ)) ≤ (Fm1.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (hF_mono m)
    have hc_mul_mono : c * (Fm.card : ℝ) ≤ c * (Fm1.card : ℝ) :=
      mul_le_mul_of_nonneg_left hmono_card hc_pos.le
    linarith
  -- Deduce exponential growth (1 + c)^m ≤ #(F m) for all m : ℕ
  have hexp : ∀ m : ℕ, (1 + c) ^ m ≤ ((F m).card : ℝ) := by
    intro m
    induction m with
    | zero => simpa using hF0_pos
    | succ m ih =>
        calc
          (1 + c) ^ (m + 1) = (1 + c) * (1 + c) ^ m := pow_succ' (1 + c) m
          _ ≤ (1 + c) * ((F m).card : ℝ) := mul_le_mul_of_nonneg_left ih (by linarith)
          _ ≤ ((F (m + 1)).card : ℝ) := hstep m
  -- Upper bound #(F m) ≤ (2 * (m + 1) / ρ + 1) ^ (2 * d)
  have hpoly : ∀ m : ℕ, ((F m).card : ℝ) ≤ (2 * (m + 1 : ℝ) / ρ + 1) ^ (2 * d) := by
    intro m
    set Tm := (F m).image Subtype.val
    have hTm_card : Tm.card = (F m).card :=
      Finset.card_image_of_injective (F m) Subtype.val_injective
    have hTm_in : ∀ x ∈ Tm,
        (0 : EuclideanSpace ℝ (Fin (2 * d))) ∈ ball x (m + 1 : ℝ) := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      have hv_lt : ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖ < (m + 1 : ℝ) := (hmem_F m v).mp hv
      simpa [mem_ball, dist_zero_left] using hv_lt
    have hTm_sep : ∀ x ∈ Tm, ∀ y ∈ Tm, x ≠ y → ρ ≤ dist x y := by
      intro x hx y hy hxy
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
      exact hΛ_sep u v hxy
    rw [← hTm_card]
    exact card_sep_in_ball_le hN Tm 0 (by positivity) hρ hTm_in hTm_sep
  -- Evaluate at m = k * (2 * d) to cancel the (2 * d)-th power and contradict quadratic growth
  have hlin_bound : ∀ k : ℕ, (1 + c) ^ k ≤ 2 * ((k * (2 * d) : ℕ) + 1 : ℝ) / ρ + 1 := by
    intro k
    have h1 := le_trans (hexp (k * (2 * d))) (hpoly (k * (2 * d)))
    rw [pow_mul] at h1
    by_contra hlt
    push Not at hlt
    have hbase_nn : 0 ≤ 2 * ((k * (2 * d) : ℕ) + 1 : ℝ) / ρ + 1 := by positivity
    have hpow_lt :
        (2 * ((k * (2 * d) : ℕ) + 1 : ℝ) / ρ + 1) ^ (2 * d) < ((1 + c) ^ k) ^ (2 * d) :=
      pow_lt_pow_left₀ hlt hbase_nn hN.ne'
    linarith
  -- Choose explicit k large enough that k(k - 1)/2 * c^2 > 2 * (2 * d * k + 1) / ρ
  set A : ℝ := 2 * ((2 * d : ℕ) : ℝ) / ρ
  set B : ℝ := 2 / ρ
  set k : ℕ := Nat.floor ((2 * A + 2 * B + 2) / c ^ 2) + 2
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by
    have : 2 ≤ k := by omega
    exact_mod_cast this
  have hk_gt : (2 * A + 2 * B + 2) / c ^ 2 < (k : ℝ) - 1 := by
    have hfl := Nat.lt_floor_add_one ((2 * A + 2 * B + 2) / c ^ 2)
    have hk_cast : (k : ℝ) - 1 = (Nat.floor ((2 * A + 2 * B + 2) / c ^ 2) : ℝ) + 1 := by
      push_cast [k]
      ring
    linarith
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
  have hk1_c2 : 2 * A + 2 * B + 2 < ((k : ℝ) - 1) * c ^ 2 :=
    (div_lt_iff₀ hc2_pos).mp hk_gt
  have hquad := quadratic_binom_le_pow hc_pos.le k
  have hlin := hlin_bound k
  have hlin' : (1 + c) ^ k ≤ A * (k : ℝ) + B + 1 := by
    have heq : 2 * ((k * (2 * d) : ℕ) + 1 : ℝ) / ρ + 1 = A * (k : ℝ) + B + 1 := by
      dsimp only [A, B]
      push_cast
      ring
    rwa [heq] at hlin
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hmul_k : (k : ℝ) * (2 * A + 2 * B + 2) < (k : ℝ) * (((k : ℝ) - 1) * c ^ 2) :=
    mul_lt_mul_of_pos_left hk1_c2 (by linarith)
  have hB_le : 2 * B ≤ 2 * B * (k : ℝ) := by
    have hB_nn : 0 ≤ 2 * B := by dsimp only [B]; positivity
    nlinarith
  have hkc_nn : 0 ≤ (k : ℝ) * c := by positivity
  linarith

end SawinLemma2Proof
