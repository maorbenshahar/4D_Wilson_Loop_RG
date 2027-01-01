module

public import CoreLean.WilsonLoop.Core.ChainSourceFrame
public import CoreLean.WilsonLoop.Core.ChangeOfBase
public import CoreLean.WilsonLoop.Core.StraightLiftLocalBounds
public import CoreLean.WilsonLoop.Core.StraightLiftLocality

/-!
# Gauge covariance of the transpose of the corrected straight lift

The corrected straight lift of Supplement `lem:form-lift` is covariant under a unitary change of
gauge (`straightLift_gauge`), and so is its transpose. With the locality of the transposed lift in
the gauge field this brings the transposed lift at a coarse bond into a local gauge in which the
gauge field is near `1`, where its bounds are known.

## Main statements

* `straightLiftT_gauge`: covariance of the transposed lift.
* `straightLiftT_apply_eq_Ad_inv`: the transposed lift at a coarse bond is the transposed lift, in
  a local gauge, at any gauge field which is near `1` everywhere and agrees with the gauge
  transform around the first end.
* `exists_norm_straightLiftT_apply_le_of_gauge`: the transposed lift at a coarse bond is bounded
  by the supremum of its argument near the bond, if the gauge field is near `1` around the first
  end in some unitary gauge.

## Implementation notes

The covariance of the lift holds where the relative averages are in their charts (`GoodAt`,
`LoopsGood`) at the retained bonds. For the local statements the gauge field in the local gauge is
continued by `1` (`Config.restrictOn`); the continued field has small plaquettes on the whole torus,
so that the charts hold at every bond. The form is read within `9h + 3` fine steps of the first
end, the range of `exists_norm_straightLiftT_sub_le`; the sharp range of `lem:form-lift`(ii) is not
claimed here.

## References

Supplement `lem:form-lift`(ii), (iv), `lem:change-of-base`(iii) (the operators in the local gauge),
`lem:regular-averages`(i) (the transpose of the lift). Core `lem:covariance`,
`prop:relative-average`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean.MultiscaleAverages

open RelativeAverage LatticePaths ConcretePairing Blocks BlockHolonomies
open WilsonLoop (bondsIn siteBox EqOnBondsIn)

variable {N h m k j : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => nn h m k j
local notation "Coarse" => nn h m k (j + 1)

/-- **The transposed lift is covariant** (Supplement `lem:form-lift`(ii), (iv)):
`𝓛(V^u)ᵀ Ad_u = Ad_{u ∘ L} 𝓛(V)ᵀ` for a unitary gauge transformation `u`, where the relative
averages of `V` are in their charts at the retained bonds. -/
theorem straightLiftT_gauge {V : Config N Fine} {u : Site Fine → GLN} (hj : j < k)
    (hn : 4 * h + 4 ≤ Fine) (hu : ∀ z, IsU (u z)) (D : Site Coarse → Prop)
    (hreg : ∀ μ y, (μ, y) ∈ Form1.bondsIn D → GoodAt V (up h m k j y) h ∧
      GoodAt V (cPlus (up h m k j y) μ h) h ∧ LoopsGood V (up h m k j y) μ h)
    (g : Form1 N Fine) :
    straightLiftT (V.gauge u) hj D (AdF1 u g) = AdF1 (u ∘ up h m k j) (straightLiftT V hj D g) :=
  stepTranspose_gauge _ _ _ _ _ (straightLift_gauge V hj D u hn hu hreg) g

/-! ### The transposed lift in a local gauge -/

section Local

variable [NeZero N] (hj : j < k) (hn : 4 * h + 4 ≤ nn h m k j)

include hn in
/-- **The transposed lift at a coarse bond in a local gauge** (Supplement `lem:change-of-base`(iii),
`lem:regular-averages`(i)): if a gauge field `W`, unitary and within `a` of `1` on every bond with
`2^{14} √N L² a ≤ 1`, agrees with `V^u` on the bonds within `5L` of the first end `Ly`, then
`(𝓛(V)ᵀg)(y) = Ad_{u(Ly)}⁻¹ (𝓛(W)ᵀ Ad_u g)(y)`. -/
theorem straightLiftT_apply_eq_Ad_inv {V W : Config N (nn h m k j)} (y : Site (nn h m k (j + 1)))
    {u : Site (nn h m k j) → GLN} (hu : ∀ z, IsU (u z)) {a : ℝ}
    (ha' : 2 ^ 14 * Real.sqrt N * (2 * h + 1) ^ 2 * a ≤ 1)
    (hW : ∀ ν z, IsU (W ν z) ∧ ‖(W ν z : Mat) - 1‖ ≤ a)
    (hWV : EqOnBondsIn (siteBox (up h m k j y) (5 * (2 * h + 1))) W (V.gauge u))
    (g : Form1 N (nn h m k j)) (μ : Fin 4) :
    straightLiftT V hj ⊤ g μ y = Ad (u (up h m k j y))⁻¹
      (straightLiftT W hj ⊤ (AdF1 u g) μ y) := by
  have hP : PlaqBoundHS W Set.univ (4 * a) :=
    plaqBoundHS_of_norm_sub_one_le fun μ x _ _ ↦ hW μ x
  have hWg : W.IsGaugeField := fun ν z ↦ (hW ν z).1
  have ha : 0 ≤ a := (norm_nonneg _).trans (hW 0 0).2
  have hg (z : Site (nn h m k j)) : GoodAt W z h :=
    goodAt_of_plaqBoundHS hWg (hP.mono (Set.subset_univ _) le_rfl) (by nlinarith)
  have hl (y' : Site (nn h m k (j + 1))) (κ : Fin 4) : LoopsGood W (up h m k j y') κ h :=
    loopsGood_of_plaqBoundHS hWg (hP.mono (Set.subset_univ _) le_rfl) (by nlinarith)
  have hcov := congrFun (congrFun
    (straightLiftT_gauge (u := u⁻¹) hj hn (fun z ↦ (hu z).inv) ⊤
      (fun κ y' _ ↦ ⟨hg _, hg _, hl y' κ⟩) (AdF1 u g)) μ) y
  rw [show AdF1 u⁻¹ (AdF1 u g) = g from AdF_inv' u g] at hcov
  refine Eq.trans ?_ hcov
  refine straightLiftT_congr_config hj hn y (fun b hb ↦ ?_) μ
  rw [← Config.gauge_gauge_inv V u]
  exact (EqOnBondsIn.gauge hWV (fun _ _ ↦ rfl) b hb).symm

/-- **The transposed lift near a gauge field which is near `1` in a local gauge** (Supplement
`lem:change-of-base`(iii), the operators; `lem:regular-averages`(i), the transpose of the lift):
its value at a coarse bond is at most `K` times the supremum of the form within `9h + 3` of the
first end, if in some unitary gauge the gauge field is within `a ≤ c` of `1` on the bonds within
`5L` of the first end. -/
theorem exists_norm_straightLiftT_apply_le_of_gauge (N h : ℕ) [NeZero N] :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {V : Config N (nn h m k j)} (y : Site (nn h m k (j + 1)))
        {u : Site (nn h m k j) → (Matrix (Fin N) (Fin N) ℂ)ˣ}, (∀ z, IsU (u z)) →
      ∀ {a : ℝ}, 0 ≤ a → a ≤ c →
      (∀ b ∈ bondsIn (siteBox (up h m k j y) (5 * (2 * h + 1))),
        IsU (V.gauge u b.1 b.2) ∧ ‖(V.gauge u b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a) →
      ∀ {g : Form1 N (nn h m k j)} {M : ℝ}, 0 ≤ M →
      (∀ κ x, dinf x (up h m k j y) ≤ 9 * h + 3 → ‖g κ x‖ ≤ M) →
      ∀ μ, ‖straightLiftT V hj ⊤ g μ y‖ ≤ K * M := by
  obtain ⟨c, K, hc, hK, H⟩ := exists_norm_straightLiftT_sub_le N h
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  refine ⟨min c (1 / (2 ^ 14 * Real.sqrt N * (2 * h + 1) ^ 2)), K, by positivity, hK, ?_⟩
  intro m k j hj hn V y u hu a ha hac hV g M hM hg μ
  have ha' : 2 ^ 14 * Real.sqrt N * (2 * h + 1) ^ 2 * a ≤ 1 := by
    have := hac.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set S := siteBox (up h m k j y) (5 * (2 * h + 1))
  have hpair : IsNearOnePair ((V.gauge u).restrictOn S) ((V.gauge u).restrictOn S) a 0 :=
    .restrictOn ha le_rfl fun b hb ↦
      ⟨(hV b hb).1, (hV b hb).1, (hV b hb).2, (hV b hb).2, by simp⟩
  rw [straightLiftT_apply_eq_Ad_inv hj hn y hu ha'
    (fun ν z ↦ ⟨hpair.gauge ν z, hpair.near ν z⟩) ((V.gauge u).eqOnBondsIn_restrictOn S),
    SupportCont.opNorm_Ad_unitary (hu _).inv]
  refine (H hj hn hpair (hac.trans (min_le_left _ _)) μ y hM (fun κ x hx ↦ ?_)).1
  · change ‖Ad (u x) (g κ x)‖ ≤ M
    rw [SupportCont.opNorm_Ad_unitary (hu x)]
    exact hg κ x hx

end Local

end CoreLean.MultiscaleAverages
