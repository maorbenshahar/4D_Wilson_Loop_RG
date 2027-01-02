module

public import CoreLean.WilsonLoop.Proof.EarlySecondFamily
public import CoreLean.WilsonLoop.Proof.StoppedExponentSplit
import CoreLean.WilsonLoop.Proof.EarlyFirstFamily

/-!
# The early orders in the exponent of a stopped term

## Main statement

`CoreTerm.exists_exponent_eq_late_add_error` combines the two sums through the full
order `l` into one complex error. Each determining point of layer `m` pays a geometric
tail for the first family and a multiple of `H ^ (2 - b')` for the second family and
the uncollected operation terms. The late action, the remaining centred sum, the
boundary terms, the constant and the relics stay in the identity.

## Implementation notes

The index `j : Fin n` represents order `j + 1`. The counterterms through the cut
belong to the early sums, and those above it belong to `DensityCouplings.lateAction`.
The reference couplings `g` enter only the estimates. The action uses the couplings
and coefficients of `D` throughout.

The exponent in the layer weight uses natural subtraction. In particular, at the
terminal cut `l = n` the last layer retains its full weight even though the late sum
is empty.

## Use in the comparison

For a term of a density, `CoreTerm.IsDensityTerm.cutoff` supplies the cutoffs.
On its history at a nonzero test, `CoreTerm.HasRegularValues` specialises to
the first-family hypothesis here. The other two bounds are needed order by
order, since the summation uses a different power of the reference coupling
for each family.

For Supplement `prop:two-run-stopping`, take real parts at the cuts `l` in A and
`l + 1` in B. The real part of the error is bounded in absolute value by its norm.
At layer `m` in B the lag is `m - (l + 1) = (m - 1) - l`. The shift of the cut
and of the final order leaves the gap `H` unchanged.

For a uniform comparison, fix `r` and upper bounds for the coefficients of the
exponential and of `H ^ (2 - b')` in both runs before varying `K`. Their maximum
gives a common coefficient for `StoppingTerms.Matching.exists_sub_sum_of_layer_bounds`.
The factor two there comes from comparing the two runs. This calculation concerns
one constituent and makes no assertion about the logarithm of a sum over a fibre.

## References

* Supplement `prop:two-run-stopping`, `eq:stopped-density`.
* Core `thm:inductive`(iii), `eq:theorem-two`.
* [WL] `eq:effective-action`, `eq:regular-part`, `eq:r-bound`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop

/-- Convert the first family's geometric weight in Supplement `prop:two-run-stopping`
at any natural lag, including zero. The endpoint rate gives equality. -/
private theorem early_layer_weight_le {L b r : ℝ} (hL : 0 < L)
    (hr : 4 * r ≤ b * Real.log L) (k : ℕ) :
    (L ^ (-b)) ^ k ≤ Real.exp (-(4 * r) * k) := by
  rw [Real.rpow_def_of_pos hL, ← Real.exp_nat_mul, mul_neg, mul_comm (Real.log L),
    mul_comm (k : ℝ), Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (neg_le_neg hr) (Nat.cast_nonneg _)

/-- In Supplement `eq:stopped-density`, charge the two early estimates to the same
layers. The cost `B` of the second family and the operation terms is independent
of the layer. Only the first coefficient needs a sign condition. -/
private theorem Label.sum_early_layer_weights_le {C : CubeSystem} {n : ℕ}
    (d : Label C n) (l : ℕ) {E b r : ℝ} (hE : 0 ≤ E) (hb : 0 < b)
    (hr : 4 * r ≤ b * Real.log C.L) (B : ℝ) :
    E * (1 - (C.L : ℝ) ^ (-b))⁻¹ *
        (∑ m : Fin (n + 1),
          (#(d.toDomainSeq.layer m ((Nat.le_of_lt_succ m.isLt).trans d.ord_le)) : ℝ) *
            ((C.L : ℝ) ^ (-b)) ^ (m.val - l)) +
      B * (∑ m : Fin (n + 1),
        (#(d.toDomainSeq.layer m ((Nat.le_of_lt_succ m.isLt).trans d.ord_le)) : ℝ)) ≤
    ∑ m : Fin (n + 1),
      (#(d.toDomainSeq.layer m ((Nat.le_of_lt_succ m.isLt).trans d.ord_le)) : ℝ) *
        (E * (1 - (C.L : ℝ) ^ (-b))⁻¹ * Real.exp (-(4 * r) * (m.val - l : ℕ)) + B) := by
  have hL : (1 : ℝ) < C.L := by exact_mod_cast C.one_lt_L
  have hq := Real.rpow_lt_one_of_one_lt_of_neg hL (neg_neg_of_pos hb)
  have hcoeff := mul_nonneg hE (inv_nonneg.mpr (sub_nonneg.mpr hq.le))
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun m _ ↦ ?_
  rw [mul_add, mul_left_comm, mul_comm B]
  exact add_le_add_left
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (early_layer_weight_le (zero_lt_one.trans hL) hr _) hcoeff)
      (Nat.cast_nonneg _)) _

/-- The contribution through order `l` to a single term in Supplement
`prop:two-run-stopping`. The large-field region is assumed empty at the cut and
the cutoffs are assumed as in Core `def:density`(i). Later orders may have large
fields.

The first-family bound at this background (`hV`) and the individual early bounds
for the second family (`he`) and the operation terms (`hr`) are assumed here
(expected from Core `eq:theorem-two` with [WL] `eq:regular-part` and `eq:r-bound`).
On the full inner sets one takes `X j = Y j = univ`. The slope assumption on the
reference couplings is as in Supplement `lem:young-constants`. The estimate holds
for every cut with gap at least `H ≥ 1` and every rate with `4r ≤ b log L`. -/
theorem CoreTerm.exists_exponent_eq_late_add_error
    {N n : ℕ} {C : CubeSystem} {G : GaugeGroup N}
    [CompactSpace G.carrier] [NeZero N] (t : CoreTerm C G n)
    (c : DensityConstants C G) (D : DensityCouplings N C) (x : t.Field) (l : Fin (n + 1))
    (hZ : t.label.Z l = ∅) (hcut : t.label.AreCutoffs t.action.cutoff)
    {E b : ℝ} (hE : 0 ≤ E) (hb : 0 < b)
    (hV : D.HasRegularValues t.label (C.spacing 0) c.hG E b (t.backgroundConfig x))
    {K H : ℕ} {s gbar b' E' : ℝ} {g : ℕ → ℝ}
    (hs : IsCouplingSlope g K s gbar) (hH : 1 ≤ H) (hlK : l.val + H ≤ K)
    (hb' : 2 < b') (hE' : 0 ≤ E') (X Y : Fin n → Finset (Site C.size))
    (he : ∀ j : Fin n, j.val < l.val →
      ‖t.action.secondRegularPartAt D t.label (C.spacing 0) c.hG (t.backgroundConfig x) j‖ ≤
        E' * g (j + 1) ^ (2 * b' - 2) * ∑ m : Fin n with j ≤ m,
          (t.label.toDomainSeq.layerCellCount (t.label.succ_le_k m) (X j) : ℝ))
    (hr : ∀ j : Fin n, j.val < l.val →
      ‖t.action.rPartAt t.label (C.spacing 0) c.hG (t.backgroundConfig x) j‖ ≤
        E' * g (j + 1) ^ (2 * b' + 2) * ∑ m : Fin n with j ≤ m,
          (t.label.toDomainSeq.layerCount (t.label.succ_le_k m) (Y j) : ℝ)) :
    ∀ r : ℝ, 4 * r ≤ b * Real.log C.L → ∃ e : ℂ,
      t.exponent c D x = D.lateAction t.action.cutoff l n (t.backgroundConfig x) + e +
        (∑ j : Fin n with l.val ≤ j.val,
          (D.centeredRegularAt t.label (C.spacing 0) c.hG (t.backgroundConfig x) j +
            t.action.rPartAt t.label (C.spacing 0) c.hG (t.backgroundConfig x) j)) +
        t.action.boundaryPart t.label (C.spacing 0) c.hG (t.backgroundConfig x) (t.fluct x)
          (t.pending x) (t.boundaryField x) - t.action.const +
        t.action.relicPart t.label (C.spacing 0) c.hG (t.backgroundConfig x) (t.fluct x)
          (t.pending x) (t.boundaryField x) ∧
      ‖e‖ ≤ ∑ m : Fin (n + 1),
        (#(t.label.toDomainSeq.layer m ((Nat.le_of_lt_succ m.isLt).trans t.label.ord_le)) : ℝ) *
        (E * (1 - (C.L : ℝ) ^ (-b))⁻¹ * Real.exp (-(4 * r) * (m.val - l.val : ℕ)) +
          E' * (2 * (s⁻¹ ^ (b' - 1) * (1 + (b' - 2)⁻¹))) * (H : ℝ) ^ (2 - b')) := by
  intro r hrate
  have hl := Nat.le_of_lt_succ l.isLt
  -- Group just the two early sums, keeping the rest of the exponent in place.
  have hsplit := t.exponent_eq_lateAction_add_sums D c x hl
  rw [add_assoc (D.lateAction ..)] at hsplit
  refine ⟨_, hsplit, ?_⟩
  have hfirst := hV.norm_sum_first_through_le t.action D t.label _ c.hG _ hE hb hcut hl hZ
  have hrest := t.action.norm_sum_second_add_r_through_le D t.label _ c.hG _
    hs hH hlK hb' hE' X Y he hr
  exact (norm_add_le _ _).trans <| (add_le_add hfirst hrest).trans
    (t.label.sum_early_layer_weights_le l hE hb hrate _)

end CoreLean.WilsonLoop
