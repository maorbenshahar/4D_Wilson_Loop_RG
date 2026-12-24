module

public import Mathlib.Topology.MetricSpace.Basic

/-!
# The limit of a sequence from bounds on its tails

A sequence `u` in a metric space, each of whose tails `u_m, u_{m+1}, …` from an index `m` with
`p m` on stays within `r_{m+k}` of some point `b_m`, with `r → 0`, has a limit, which is every
`b_m`, when some `m` satisfies `p m`; in particular `dist (u m) b ≤ r m` for these `m`.  No
completeness is needed: the points `b_m` are given.

## Main statements

* `Filter.exists_tendsto_of_forall_exists_dist_le`.
-/

@[expose] public section

open Filter
open scoped Topology

/-- **The tails which approach some point have one limit**: if `r → 0`, some index satisfies `p`,
and for every `m` with `p m` there is a point `b` with `dist (u (m + k)) b ≤ r (m + k)` for all `k`,
then `u` converges to a point `b`, and `dist (u m) b ≤ r m` for every `m` with `p m`. -/
theorem Filter.exists_tendsto_of_forall_exists_dist_le {X : Type*} [MetricSpace X] {u : ℕ → X}
    {r : ℕ → ℝ} {p : ℕ → Prop} (hr : Tendsto r atTop (𝓝 0)) (hp : ∃ m, p m)
    (h : ∀ m, p m → ∃ b, ∀ k, dist (u (m + k)) b ≤ r (m + k)) :
    ∃ b, Tendsto u atTop (𝓝 b) ∧ ∀ m, p m → dist (u m) b ≤ r m := by
  have key : ∀ m b, (∀ k, dist (u (m + k)) b ≤ r (m + k)) → Tendsto u atTop (𝓝 b) :=
    fun m b hb ↦ tendsto_iff_dist_tendsto_zero.2 <|
      squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) (eventually_atTop.2 ⟨m, fun i hi ↦ by
        simpa only [Nat.add_sub_cancel' hi] using hb (i - m)⟩) hr
  obtain ⟨m₀, hm₀⟩ := hp
  obtain ⟨b, hb⟩ := h m₀ hm₀
  refine ⟨b, key m₀ b hb, fun m hm ↦ ?_⟩
  obtain ⟨b', hb'⟩ := h m hm
  obtain rfl := tendsto_nhds_unique (key m b' hb') (key m₀ b hb)
  exact hb' 0
