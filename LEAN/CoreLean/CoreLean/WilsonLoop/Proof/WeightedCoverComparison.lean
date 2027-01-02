module

public import CoreLean.WilsonLoop.Proof.RootPairs
public import CoreLean.WilsonLoop.Proof.SquareGases
public import CoreLean.WilsonLoop.Proof.TorusGasTail

/-!
# Comparison of successive covers from a weighted polymer bound

## Main statement

`TorusGasSequence.controlled_of_weighted_readings` proves the weighted cluster bound on
each cover, the comparison with the next cover and the rooted estimate to the limit on
one common cluster type. A cluster absent on a cover can have weight zero there.

## Implementation notes

At each root, the same majorant `w` bounds individual activities and the norms of pairs.
Keeping the charge `d` gives the two tail estimates. Dropping it by monotonicity gives
the unweighted part of the pair bound needed for the comparison. A polymer may have
different partners in different clusters.

## References

[WL] `lem:root-bound`, `eq:kp-condition`, `lem:locality`, `prop:torus-consistency`(i)–(ii),
`eq:root-bound-pair`, `eq:torus-comparison`, `eq:torus-limit`.
-/

public section

namespace CoreLean.WilsonLoop.TorusGasSequence

variable {K ι : Type*}

/-- **Control and the rooted distance to the limit** ([WL] `prop:torus-consistency`(i)–(ii)).
In `eq:torus-comparison`, `C exp (-x L^m)` bounds each of the three contributions from
the pairs on `A m b` and the two tails. Telescoping on the fixed index set gives twice the total in
`eq:torus-limit`. Independence across sequences requires a separate common-cover comparison.

For the reference gases the following inputs are assumed here.
* The rooted readings, weight identities and injections, including the partner maps in
  `pair`, are expected from `lem:locality`(i). The ordinary reading need only be injective
  on the nonzero support at the root.
* The common majorant in `hc` and `(pair m b).pair_le` is expected from the product estimates in
  `prop:torus-consistency`(iii). Its weighted KP condition and rooted polymer sum in `hroot`
  are expected from `eq:kp-condition` and the first bound of `eq:root-bound` for the pairs.
* The nonnegative costs and `hread` are expected from `lem:root-bound`. Outside `A m b`,
  `hcost` requires a large cost at the root whenever either weight is nonzero. To deduce
  this from `eq:network-diameter` and `lem:torus-condition`, take `A m b` to contain every
  cluster at `b` that embeds in `T_m` and has nonzero weight on either cover.
* The scale bounds `hx`, `hL` and `hs`
  are expected from `eq:torus-margin-bound`, `eq:blocking-factor-condition` and
  `eq:torus-margin`. -/
theorem controlled_of_weighted_readings (S : TorusGasSequence K ι)
    {Q Q' : ℕ → ι → Type*} (G : ∀ m b, HardCoreGas (Q m b)) (G' : ∀ m b, HardCoreGas (Q' m b))
    (rooted : ∀ m b, Set (Q m b)) (A : ℕ → ι → Set K) (s : ℕ → ℝ)
    (read : ∀ m b, K → Multiset (Q m b)) {w d a : ∀ m b, Q m b → ℝ}
    {D : K → ℝ} {C x L : ℝ} (hD : 0 ≤ D)
    (hx : 1 ≤ x) (hL : 2 ≤ L) (hs : ∀ m, x * L ^ m ≤ s m)
    (hcost : ∀ m b Γ, Γ ∉ A m b → b ∈ S.positions Γ →
      S.torusWeight m Γ ≠ 0 ∨ S.torusWeight (m + 1) Γ ≠ 0 → x * L ^ m ≤ D Γ)
    (hc : ∀ m b q, ‖(G m b).activity q‖ ≤ w m b q) (hd : ∀ m b q, 0 ≤ d m b q)
    (hroot : ∀ m b, (G m b).KP (fun q ↦ w m b q * Real.exp (d m b q)) (a m b) ∧
      ∃ z ≤ C, HasSum (fun q : rooted m b ↦
        w m b q * Real.exp (a m b q + d m b q)) z)
    (hw : ∀ m b Γ, b ∈ S.positions Γ → S.torusWeight m Γ ≠ 0 →
      S.torusWeight m Γ = (G m b).clusterWeight (read m b Γ))
    (hpos : ∀ m b Γ, b ∈ S.positions Γ → S.torusWeight m Γ ≠ 0 → ∃ q ∈ read m b Γ, q ∈ rooted m b)
    (hinj : ∀ m b, Set.InjOn (read m b) {Γ | b ∈ S.positions Γ ∧ S.torusWeight m Γ ≠ 0})
    (hread : ∀ m b Γ, b ∈ S.positions Γ → S.torusWeight m Γ ≠ 0 →
      D Γ ≤ ((read m b Γ).map (d m b)).sum)
    (pair : ∀ m b, S.RootPairReading m {Γ | Γ ∈ A m b ∧ b ∈ S.positions Γ}
      (G m b) (G' m b) (rooted m b) (s m) (w m b)) :
    S.Controlled (fun m ↦ 3 * C * Real.exp (-(x * L ^ m))) D C ∧
      ∀ m b, ∑' Γ, (ClusterGas.mk S.positions (S.torusWeight m - S.limitWeight)).rootNorm b Γ ≤
        2 * (3 * C) * Real.exp (-(x * L ^ m)) := by
  -- Keep the charge for the ordinary root bound on every cover.
  have weighted (m : ℕ) (b : ι) :
      Summable (fun q : rooted m b ↦ w m b q * Real.exp (a m b q + d m b q)) ∧
        ∑' q : rooted m b, w m b q * Real.exp (a m b q + d m b q) ≤ C := by
    obtain ⟨z, hz, hsum⟩ := (hroot m b).2
    exact ⟨hsum.summable, hsum.tsum_eq.le.trans hz⟩
  have hg := S.rootBounded_of_KP_root G rooted read hc (fun m b ↦ (hroot m b).1)
    (fun m b ↦ (weighted m b).1) (fun m b ↦ (weighted m b).2) hw hpos hinj hread
  -- At any root the weighted sum forces C ≥ 0. Without roots only summability remains.
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨b⟩⟩
  · refine ⟨⟨?_, hg⟩, fun _ b ↦ hι.elim b⟩
    exact ⟨(Real.summable_exp_neg_mul_pow hx hL).mul_left _, fun _ b ↦ hι.elim b,
      fun _ b ↦ hι.elim b⟩
  have hw₀ (m : ℕ) (b : ι) (q : Q m b) : 0 ≤ w m b q := (norm_nonneg _).trans (hc m b q)
  have hC : 0 ≤ C := (tsum_nonneg fun q : rooted 0 b ↦
    mul_nonneg (hw₀ 0 b q) (Real.exp_pos (a 0 b q + d 0 b q)).le).trans (weighted 0 b).2
  -- For the pairs, removing the charge preserves both polymer bounds.
  have hKP (m : ℕ) (b : ι) : (G m b).KP (w m b) (a m b) :=
    (hroot m b).1.mono (hw₀ m b) fun q ↦
      le_mul_of_one_le_right (hw₀ m b q) (Real.one_le_exp (hd m b q))
  have unweighted (m : ℕ) (b : ι) :
      Summable (fun q : rooted m b ↦ w m b q * Real.exp (a m b q)) ∧
        ∑' q : rooted m b, w m b q * Real.exp (a m b q) ≤ C := by
    have hle (q : rooted m b) :
        w m b q * Real.exp (a m b q) ≤ w m b q * Real.exp (a m b q + d m b q) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (le_add_of_nonneg_right (hd m b q))) (hw₀ m b q)
    obtain ⟨hsum, hbound⟩ := weighted m b
    have hs' := hsum.of_nonneg_of_le
      (fun q : rooted m b ↦ mul_nonneg (hw₀ m b q) (Real.exp_pos (a m b q)).le) hle
    exact ⟨hs', (hs'.tsum_le_tsum hle hsum).trans hbound⟩
  have h := S.controlled_of_root_pair_readings G G' rooted A s hD hC hg hx hL hs hcost hw₀ hKP
    (fun m b ↦ (unweighted m b).1) (fun m b ↦ (unweighted m b).2) pair
  exact ⟨h, h.consistent.tsum_rootNorm_sub_le_of_cover_bound (by positivity) hx hL⟩

end CoreLean.WilsonLoop.TorusGasSequence
