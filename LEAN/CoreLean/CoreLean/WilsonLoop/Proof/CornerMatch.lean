module

public import CoreLean.WilsonLoop.Cluster.RootMatch
public import CoreLean.WilsonLoop.Proof.ReferenceGas

/-!
# Matches of the short clusters of two limit gases — the corner coefficient

In the proof of [WL] `lem:coefficients`(ii) the density of the bent path at the traversal `b` is
compared with that of a line. Only the clusters at `b` whose network has diameter less than `|b|`
correspond in the two gases (`lem:locality`(i)); the others are costly (`eq:network-diameter`). This
file turns such a correspondence, given with equal weights on large tori, into a
`ClusterGas.RootMatch` of the limit gases, the hypothesis of
`StepReferenceGases.cornerCoefficient_spec_of_rootMatch`.

## Main statements

* `TorusGasSequence.frequently_torusWeight_ne_zero`: a cluster with a nonzero limit weight has a
  nonzero weight on infinitely many tori.
* `TorusGasSequence.nonempty_rootMatch_limitGas`: the match of the limit gases at two roots from a
  correspondence of the clusters of size less than `r`.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `lem:coefficients`,
  `lem:locality`, `eq:network-diameter`, `eq:cluster-tail`, `def:r-coefficients`.
-/

public section

open Filter Finset

universe u u' v w

namespace CoreLean.WilsonLoop.TorusGasSequence

variable {K : Type v} {ι : Type w}

/-- If the limit weight of a cluster is nonzero, its weight is nonzero on infinitely many tori. No
convergence is needed: if the weights were eventually `0`, their limit would be `0`. -/
theorem frequently_torusWeight_ne_zero (S : TorusGasSequence.{u} K ι) {Γ : K}
    (h : S.limitWeight Γ ≠ 0) : ∃ᶠ m in atTop, S.torusWeight m Γ ≠ 0 := fun h0 =>
  h (tendsto_const_nhds.congr' (h0.mono fun _ hm => (not_not.1 hm).symm)).limUnder_eq

/-- **A match of two limit gases from their short clusters** ([WL] `lem:coefficients`(ii)): let the
clusters of size less than `r` at the roots `b` and `b'` correspond, with the same number of
positions and, for each of them, the same weights on all large tori, and let `c · size ≤ D` for
every cluster at the root whose weight is nonzero on infinitely many tori. Then the limit gases
match at `b` and `b'` with the error `0`, up to clusters of cost at least `cr`.

In [WL] the size is the diameter of the network, `D = a°`, `c = 2c^T_E` and `r = |b|`. The
correspondence `e`, `hcard`, `hw` is assumed here (expected from `lem:locality`(i)), and so are the
costs `hD`, `hD'` (expected from `eq:network-diameter`). -/
theorem nonempty_rootMatch_limitGas {K' ι' : Type*} (S : TorusGasSequence.{u} K ι)
    (T : TorusGasSequence.{u'} K' ι') {b : ι} {b' : ι'} {D : K → ℝ} {D' : K' → ℝ}
    (size : K → ℝ) (size' : K' → ℝ) {c r : ℝ} (hc : 0 ≤ c)
    (hD : ∀ Γ, b ∈ S.positions Γ → (∃ᶠ m in atTop, S.torusWeight m Γ ≠ 0) → c * size Γ ≤ D Γ)
    (hD' : ∀ Γ, b' ∈ T.positions Γ → (∃ᶠ m in atTop, T.torusWeight m Γ ≠ 0) →
      c * size' Γ ≤ D' Γ)
    (e : {Γ | b ∈ S.positions Γ ∧ size Γ < r} ≃ {Γ | b' ∈ T.positions Γ ∧ size' Γ < r})
    (hcard : ∀ Γ : {Γ | b ∈ S.positions Γ ∧ size Γ < r},
      #(S.positions Γ) = #(T.positions (e Γ)))
    (hw : ∀ Γ : {Γ | b ∈ S.positions Γ ∧ size Γ < r},
      ∀ᶠ m in atTop, S.torusWeight m Γ = T.torusWeight m (e Γ)) :
    Nonempty (S.limitGas.RootMatch T.limitGas b b' D D' (c * r) 0) := by
  refine ⟨.ofWeightEq e (fun _ h => h.1) (fun _ h => h.1) hcard (fun Γ => ?_)
    (fun Γ h hb h0 => ?_) (fun Γ h hb h0 => ?_)⟩
  · simp only [limitGas_weight, limitWeight, ClusterGas.limWeight, limUnder,
      Filter.map_congr (hw Γ)]
  · have hr : r ≤ size Γ := not_lt.1 fun hlt => h ⟨hb, hlt⟩
    exact (mul_le_mul_of_nonneg_left hr hc).trans (hD Γ hb (S.frequently_torusWeight_ne_zero h0))
  · have hr : r ≤ size' Γ := not_lt.1 fun hlt => h ⟨hb, hlt⟩
    exact (mul_le_mul_of_nonneg_left hr hc).trans (hD' Γ hb (T.frequently_torusWeight_ne_zero h0))

end CoreLean.WilsonLoop.TorusGasSequence
