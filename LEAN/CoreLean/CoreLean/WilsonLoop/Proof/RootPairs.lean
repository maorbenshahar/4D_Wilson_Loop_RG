module

public import CoreLean.WilsonLoop.Cluster.PairRootBound
public import CoreLean.WilsonLoop.Proof.PairedCovers

/-!
# Successive covers from a pair of gases at each root

## Main statement

`TorusGasSequence.controlled_of_root_pairs` proves the comparison of [WL]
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
* The activity majorant `hh`, `hpair` and the rooted polymer estimates `hN`, `hNC` are
  assumed here (expected from `prop:torus-consistency`(iii)). The condition `hKP` on it is
  assumed here (expected from `eq:kp-condition` for the pairs). -/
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
    (hi : ∀ m b, ∀ Γ ∈ A m b, b ∈ S.positions Γ → ∀ q ∈ read m b Γ, ∀ r ∈ read m b Γ,
      (G' m b).Incompatible (j m b Γ q) (j m b Γ r) ↔ (G m b).Incompatible q r)
    (hpair : ∀ m b, ∀ Γ ∈ A m b, b ∈ S.positions Γ → ∀ q ∈ read m b Γ,
      pairNorm ℂ (NNReal.mk (Real.exp (s m)) (Real.exp_pos _).le)
        ((G m b).activity q, (G' m b).activity (j m b Γ q)) ≤ hbar m b q) :
    S.Controlled (fun m ↦ 3 * C * Real.exp (-(x * L ^ m))) D C := by
  classical
  refine S.controlled_of_pair_bounds A s hD hC hg hx hL hs hcost fun m b ↦ ?_
  -- Extend the partner to all multisets. Only its values on the image will be used.
  let B := {Γ | Γ ∈ A m b ∧ b ∈ S.positions Γ}
  let lift := Function.extend (B.domRestrict (read m b))
    (fun Γ : B ↦ (read m b Γ).map (j m b Γ)) 0
  have hlift (Γ : K) (hΓ : Γ ∈ B) :
      lift (read m b Γ) = (read m b Γ).map (j m b Γ) :=
    (hinj m b).injective.extend_apply _ _ ⟨Γ, hΓ⟩
  -- The only position belongs exactly to the polymers at the chosen root.
  let J (q : Q m b) := Finset.univ.filter fun _ : Unit ↦ q ∈ rooted m b
  have hJ (i : Unit) : {q | i ∈ J q} = rooted m b := by
    ext q
    simp only [Set.mem_ofPred, J, Finset.mem_filter, Finset.mem_univ, true_and]
  -- Apply the root bound for pairs on the image, with no marked polymers or extra cost.
  let R := NNReal.mk (Real.exp (s m)) (Real.exp_pos _).le
  let T := read m b '' B
  have hroot := ((G m b).rootBounded_pair_of_KP (G' m b) J T lift R ∅ (C := C) zero_lt_one
    (d := fun _ ↦ 0) (a := a m b) (hh m b) (by
      rintro _ ⟨Γ, hΓ, rfl⟩
      refine ⟨j m b Γ, hlift Γ hΓ, hj m b Γ hΓ.1 hΓ.2, hi m b Γ hΓ.1 hΓ.2,
        hpair m b Γ hΓ.1 hΓ.2, ?_⟩
      simp) (by simpa using hKP m b)
    (fun i ↦ by rw [hJ i]; simpa only [add_zero] using hN m b)
    (fun i ↦ by rw [hJ i]; simpa only [add_zero] using hNC m b)).1
  -- Transfer the bound back to the compared clusters at the root.
  refine ClusterGas.exists_hasSum_pairNorm_of_rootBounded (𝕜 := ℂ) S.positions
    (S.torusWeight m) (S.torusWeight (m + 1)) b (A m b) hroot (fun Δ ↦ by simp) () (read m b)
    (hinj m b) ?_ ?_
  · intro Γ hΓ hb
    apply (G m b).mem_toClusterGas_positions.mpr
    have hp := hpos m b Γ hΓ hb
    rw [← hJ ()] at hp
    exact hp
  · intro Γ hΓ hb
    have hmem : read m b Γ ∈ T := ⟨Γ, ⟨hΓ, hb⟩, rfl⟩
    dsimp only
    rw [Set.indicator_of_mem hmem, hlift Γ ⟨hΓ, hb⟩, hw m b Γ hΓ hb, hw' m b Γ hΓ hb,
      Real.norm_of_nonneg (apply_nonneg _ _)]

end CoreLean.WilsonLoop
