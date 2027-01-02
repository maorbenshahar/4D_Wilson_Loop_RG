module

public import CoreLean.WilsonLoop.Cluster.PairRootBound
public import CoreLean.WilsonLoop.Proof.PairedCovers

/-!
# Successive covers from a pair of gases at each root

## Main statement

`TorusGasSequence.controlled_of_root_pair_readings` proves the comparison of [WL]
`prop:torus-consistency`(i) on the successive covers of (ii) from estimates on polymers.
At each cover and traversal one can use a different pair of reference gases, for instance
those of a square through the traversal and its lift.

## Implementation notes

The clusters compared at a traversal are read injectively as multisets in the first gas.
On this image each multiset has a well-defined partner, even when the map of its polymers
depends on the whole cluster. Only the polymers of that multiset need to satisfy the pair
estimate, but the same majorant must work for all the clusters at the traversal.

We mark the traversal by a single position. The unmarked case of the root bound for pairs
with zero extra cost gives the unweighted sum needed in `eq:torus-comparison`. The cost `D`
in the root bound on each torus still controls the two tails.

## References

* [WL] `lem:locality`(i), `eq:pair-norm`, `eq:root-bound-pair`, `eq:network-diameter`,
  `eq:torus-margin`, `prop:torus-consistency`.
-/

public section

universe u v w

namespace CoreLean.WilsonLoop

variable {K : Type v} {ι : Type w}

/-- Reading the compared clusters `B` at one cover and root in a pair of gases
([WL] `prop:torus-consistency`, `eq:root-bound-pair`). The rooted readings, weight identities
and partner maps are assumed here (expected from `lem:locality`(i)), as is the common activity
bound (expected from `prop:torus-consistency`(iii)). Only the clusters in `B` are constrained. -/
structure TorusGasSequence.RootPairReading (S : TorusGasSequence.{u} K ι)
    (m : ℕ) (B : Set K) {Q Q' : Type*} (G : HardCoreGas Q) (G' : HardCoreGas Q')
    (rooted : Set Q) (s : ℝ) (hbar : Q → ℝ) where
  /-- Read a cluster as a multiset of polymers in the first gas. -/
  read : K → Multiset Q
  /-- The map to the second gas may depend on the whole cluster. -/
  partner : K → Q → Q'
  /-- Each compared cluster contains a polymer at the root. -/
  pos : ∀ Γ ∈ B, ∃ q ∈ read Γ, q ∈ rooted
  /-- Compared clusters have distinct readings, so their weights are counted only once. -/
  injOn : Set.InjOn read B
  /-- The first gas gives the weight on cover `m`. -/
  weight : ∀ Γ ∈ B, S.torusWeight m Γ = G.clusterWeight (read Γ)
  /-- The partner multiset gives the weight on cover `m + 1`. -/
  weight_succ : ∀ Γ ∈ B, S.torusWeight (m + 1) Γ = G'.clusterWeight ((read Γ).map (partner Γ))
  /-- On each reading the partner map identifies the incompatibility graphs. -/
  isPartnerOn : ∀ Γ ∈ B, G.IsPartnerOn G' (partner Γ) (read Γ)
  /-- The same majorant bounds the activity pairs for all compared clusters at this root. -/
  pair_le : ∀ Γ ∈ B, ∀ q ∈ read Γ,
    pairNorm ℂ (NNReal.mk (Real.exp s) (Real.exp_pos _).le)
      (G.activity q, G'.activity (partner Γ q)) ≤ hbar q

/-- **Control of successive covers from pairs of activities** ([WL]
`prop:torus-consistency`(i)–(ii), `eq:torus-comparison`). At each cover `m` and root `b`,
suppose the compared clusters in `A m b` at `b` can be read in two gases. A common bound
`hbar m b` on the activity pairs in the norm of `eq:pair-norm`, satisfying the condition
of Kotecký and Preiss and the rooted polymer bound, gives a sum of pair norms at most
`C` there. Together with the two tails this gives control with errors `3 C exp (-x L^m)`.

For the reference gases of [WL] the application still needs the following inputs.
* The uniform root bound `hg` is assumed here (expected from `eq:root-bound`).
* The lower bounds `hx` and `hs` are assumed here (expected from `eq:torus-margin-bound`
  and `eq:torus-margin`). The cost `hcost` outside the comparison is assumed here
  (expected from `eq:network-diameter` and `lem:torus-condition`).
* The rooted readings, weight identities and local injections preserving incompatibility
  are assumed here (expected from `lem:locality`(i)).
* The majorant `hh`, the bound `pair_le` in the reading and the estimates `hN`, `hNC` are
  assumed here (expected from `prop:torus-consistency`(iii)). The condition `hKP` on it is
  assumed here (expected from `eq:kp-condition` for the pairs). -/
theorem TorusGasSequence.controlled_of_root_pair_readings
    (S : TorusGasSequence.{u} K ι) {Q Q' : ℕ → ι → Type*}
    (G : ∀ m b, HardCoreGas (Q m b)) (G' : ∀ m b, HardCoreGas (Q' m b))
    (rooted : ∀ m b, Set (Q m b)) (A : ℕ → ι → Set K) (s : ℕ → ℝ) {hbar a : ∀ m b, Q m b → ℝ}
    {D : K → ℝ} {C x L : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C) (hg : S.RootBounded D C)
    (hx : 1 ≤ x) (hL : 2 ≤ L) (hs : ∀ m, x * L ^ m ≤ s m)
    (hcost : ∀ m b Γ, Γ ∉ A m b → b ∈ S.positions Γ →
      S.torusWeight m Γ ≠ 0 ∨ S.torusWeight (m + 1) Γ ≠ 0 → x * L ^ m ≤ D Γ)
    (hh : ∀ m b q, 0 ≤ hbar m b q)
    (hKP : ∀ m b, (G m b).KP (hbar m b) (a m b))
    (hN : ∀ m b, Summable fun q : rooted m b ↦ hbar m b q * Real.exp (a m b q))
    (hNC : ∀ m b, ∑' q : rooted m b, hbar m b q * Real.exp (a m b q) ≤ C)
    (reading : ∀ m b, S.RootPairReading m {Γ | Γ ∈ A m b ∧ b ∈ S.positions Γ}
      (G m b) (G' m b) (rooted m b) (s m) (hbar m b)) :
    S.Controlled (fun m ↦ 3 * C * Real.exp (-(x * L ^ m))) D C := by
  classical
  refine S.controlled_of_pair_bounds A s hD hC hg hx hL hs hcost fun m b ↦ ?_
  -- Extend the partner to all multisets. Only its values on the image will be used.
  let r := reading m b
  let B := {Γ | Γ ∈ A m b ∧ b ∈ S.positions Γ}
  let lift := Function.extend (B.domRestrict r.read)
    (fun Γ : B ↦ (r.read Γ).map (r.partner Γ)) 0
  have hlift (Γ : K) (hΓ : Γ ∈ B) :
      lift (r.read Γ) = (r.read Γ).map (r.partner Γ) :=
    r.injOn.injective.extend_apply _ _ ⟨Γ, hΓ⟩
  -- The only position belongs exactly to the polymers at the chosen root.
  let J (q : Q m b) := Finset.univ.filter fun _ : Unit ↦ q ∈ rooted m b
  have hJ (i : Unit) : {q | i ∈ J q} = rooted m b := by
    ext q
    simp only [Set.mem_ofPred, J, Finset.mem_filter, Finset.mem_univ, true_and]
  -- Apply the root bound for pairs on the image, with no marked polymers or extra cost.
  let R := NNReal.mk (Real.exp (s m)) (Real.exp_pos _).le
  let T := r.read '' B
  have hroot := ((G m b).rootBounded_pair_of_KP_of_isPartnerOn (G' m b) J T lift R ∅
    (C := C) zero_lt_one (d := fun _ ↦ 0) (a := a m b) (hh m b) (by
      rintro _ ⟨Γ, hΓ, rfl⟩
      refine ⟨r.partner Γ, hlift Γ hΓ, r.isPartnerOn Γ hΓ, r.pair_le Γ hΓ, ?_⟩
      simp) (by simpa using hKP m b)
    (fun i ↦ by rw [hJ i]; simpa only [add_zero] using hN m b)
    (fun i ↦ by rw [hJ i]; simpa only [add_zero] using hNC m b)).1
  -- Transfer the bound back to the compared clusters at the root.
  refine ClusterGas.exists_hasSum_pairNorm_of_rootBounded (𝕜 := ℂ) S.positions
    (S.torusWeight m) (S.torusWeight (m + 1)) b (A m b) hroot (fun Δ ↦ by simp) () r.read
    r.injOn ?_ ?_
  · intro Γ hΓ hb
    apply (G m b).mem_toClusterGas_positions.mpr
    simpa only [J, Finset.mem_filter, Finset.mem_univ, true_and] using r.pos Γ ⟨hΓ, hb⟩
  · intro Γ hΓ hb
    have hB : Γ ∈ B := ⟨hΓ, hb⟩
    have hmem : r.read Γ ∈ T := ⟨Γ, hB, rfl⟩
    dsimp only
    rw [Set.indicator_of_mem hmem, hlift Γ hB, r.weight Γ hB, r.weight_succ Γ hB,
      Real.norm_of_nonneg (apply_nonneg _ _)]

/-- The control of successive covers in [WL] `prop:torus-consistency`(i)–(ii) with the fields
of each `RootPairReading` supplied separately. -/
@[deprecated TorusGasSequence.controlled_of_root_pair_readings +typeChanged (since := "2027-01-01")]
theorem TorusGasSequence.controlled_of_root_pairs (S : TorusGasSequence.{u} K ι)
    {Q Q' : ℕ → ι → Type*}
    (G : ∀ m b, HardCoreGas (Q m b)) (G' : ∀ m b, HardCoreGas (Q' m b))
    (rooted : ∀ m b, Set (Q m b)) (A : ℕ → ι → Set K) (read : ∀ m b, K → Multiset (Q m b))
    (j : ∀ m b, K → Q m b → Q' m b) (s : ℕ → ℝ) {hbar a : ∀ m b, Q m b → ℝ}
    {D : K → ℝ} {C x L : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C) (hg : S.RootBounded D C)
    (hx : 1 ≤ x) (hL : 2 ≤ L) (hs : ∀ m, x * L ^ m ≤ s m)
    (hcost : ∀ m b Γ, Γ ∉ A m b → b ∈ S.positions Γ →
      S.torusWeight m Γ ≠ 0 ∨ S.torusWeight (m + 1) Γ ≠ 0 → x * L ^ m ≤ D Γ)
    (hh : ∀ m b q, 0 ≤ hbar m b q)
    (hKP : ∀ m b, (G m b).KP (hbar m b) (a m b))
    (hN : ∀ m b, Summable fun q : rooted m b ↦ hbar m b q * Real.exp (a m b q))
    (hNC : ∀ m b, ∑' q : rooted m b, hbar m b q * Real.exp (a m b q) ≤ C)
    (hpos : ∀ m b, ∀ Γ ∈ A m b, b ∈ S.positions Γ → ∃ q ∈ read m b Γ, q ∈ rooted m b)
    (hinj : ∀ m b, Set.InjOn (read m b) {Γ | Γ ∈ A m b ∧ b ∈ S.positions Γ})
    (hw : ∀ m b, ∀ Γ ∈ A m b, b ∈ S.positions Γ →
      S.torusWeight m Γ = (G m b).clusterWeight (read m b Γ))
    (hw' : ∀ m b, ∀ Γ ∈ A m b, b ∈ S.positions Γ →
      S.torusWeight (m + 1) Γ = (G' m b).clusterWeight ((read m b Γ).map (j m b Γ)))
    (hj : ∀ m b, ∀ Γ ∈ A m b, b ∈ S.positions Γ → Set.InjOn (j m b Γ) {q | q ∈ read m b Γ})
    (hi : ∀ m b, ∀ Γ ∈ A m b, b ∈ S.positions Γ →
      (G m b).SameIncompatibilityOn (G' m b) (j m b Γ) (read m b Γ))
    (hpair : ∀ m b, ∀ Γ ∈ A m b, b ∈ S.positions Γ → ∀ q ∈ read m b Γ,
      pairNorm ℂ (NNReal.mk (Real.exp (s m)) (Real.exp_pos _).le)
        ((G m b).activity q, (G' m b).activity (j m b Γ q)) ≤ hbar m b q) :
    S.Controlled (fun m ↦ 3 * C * Real.exp (-(x * L ^ m))) D C :=
  S.controlled_of_root_pair_readings G G' rooted A s hD hC hg hx hL hs hcost hh hKP hN hNC
    fun m b ↦ {
      read := read m b
      partner := j m b
      pos := fun Γ h ↦ hpos m b Γ h.1 h.2
      injOn := hinj m b
      weight := fun Γ h ↦ hw m b Γ h.1 h.2
      weight_succ := fun Γ h ↦ hw' m b Γ h.1 h.2
      isPartnerOn := fun Γ h ↦ ⟨hj m b Γ h.1 h.2, hi m b Γ h.1 h.2⟩
      pair_le := fun Γ h ↦ hpair m b Γ h.1 h.2 }

end CoreLean.WilsonLoop
