import CoreLean.UnitLocalFieldProof
import CoreLean.WilsonLoop.Core.ConeAveragesInBall
import CoreLean.WilsonLoop.Core.MovedAverageLoops
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.ExpSubOne

/-!
# The averages of a configuration small on a cube take the first branch

`lem:unit-local-field` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) asserts, for a
configuration `𝐔 = e^{i a₀ A''} U` small on a cube `□̃⁹` with numbers `(α, α₁)`,
`α + α₁ ≤ c_av`, that "the average `M^n(𝐔)(c)` is defined" at the bonds `c` of `T^{(n)}` whose
blocks of order `n` lie in the cube: the loops of the averages of the orders `i < n` on the
backward cone of `c` lie in the ball of radius `r_G` of `def:average`, so that every average of
the cone takes the first branch of `eq:average`.  Upstream proves the decomposition of the lemma
(`RetainedUnit.unitLocalField`) for its holomorphic average `Vq` (the domain `True` and the series
`LogM`), which takes the first branch everywhere.  This file proves the missing assertion: for
`α + α₁` small, depending on `G`, `L` and the radius `r`, the iterated average with the domain
`‖W - 1‖ ≤ r` (the Core's `M^n`) is upstream's holomorphic average at these bonds.

The proof follows the Core's: the sites whose blocks of order `l` lie in the cube form a family
closed under the blocks (`isBlockClosed_sitesWithBlocksIn`); at a bond of the order `l + 1` of the
family, the loops at the holomorphic average of the order `l` lie in a ball of radius
`e^{K(α + α₁)} - 1` (`MultiscaleAverages.exists_loopsIn_inBall_Mpow_moveC`, from
`prop:regular-averages` and `prop:relative-average-order`); on such a family the two averages agree
(`MultiscaleAverages.agreeCone_inBall_of_loopsIn`).

## Main definitions

* `CoreLean.RetainedUnit.sitesWithBlocksIn S Q l`: the sites of `T^{(l)}`, `l ≤ k`, whose blocks
  of order `l` lie in the set `Q` of fine sites.
* `CoreLean.RetainedUnit.MoveBoundsOn` collects the two regional bounds on a family of sites.

## Main statements

* `CoreLean.RetainedUnit.isBlockClosed_sitesWithBlocksIn`: the family is closed under the blocks.
* `CoreLean.RetainedUnit.exists_loopsIn_and_agreeCone_moveC` gives the loop bound and agreement
  for any block-closed family with the regional bounds on its bonds.
* `CoreLean.RetainedUnit.loopsIn_inBall_Mpow_moveC_of_plaqWith`: the loops of the holomorphic
  averages at its bonds lie in a ball of radius `e^{K(α + α₁)} - 1`.
* `CoreLean.RetainedUnit.Mpow_inBall_moveC_eq_of_plaqWith`: the Core's average of order `n` of
  `e^{iA''} U₀` is upstream's holomorphic average at the bonds of `T^{(n)}` whose blocks lie in
  the cube, for `α + α₁` small.

## References

* Core, `def:average`, `lem:average`(ii), `lem:average-domain`, `lem:unit-local-field`,
  `def:walk-cubes`(iv), `prop:regular-averages`, `prop:relative-average-order`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RetainedUnit

open Lattices SeqDom SequenceAverages MultiscaleAverages LatticePaths RelativeAverage
  RegularAverages AxialStraightLattice AxialReference RetainedGauge BlockHolonomies SFBounds

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The sites whose blocks lie in a set -/

/-- **The sites of `T^{(l)}` whose blocks of order `l` lie in a set `Q`** of fine sites, `l ≤ k`
(Core, the bonds `c` with `B^n(c) ⊂ □̃⁹` of `lem:unit-local-field`, and their backward cones). -/
def sitesWithBlocksIn (S : SeqDom) (Q : Set (Site (SequenceAverages.N0 S))) (l : ℕ) :
    Set (Site (nn (hS S) S.mT S.k l)) :=
  {y | l ≤ S.k ∧ blockN S l y ⊆ Q}

@[simp]
theorem mem_sitesWithBlocksIn {S : SeqDom} {Q : Set (Site (SequenceAverages.N0 S))} {l : ℕ}
    {y : Site (nn (hS S) S.mT S.k l)} :
    y ∈ sitesWithBlocksIn S Q l ↔ l ≤ S.k ∧ blockN S l y ⊆ Q :=
  Iff.rfl

/-- **The blocks of the points of a block lie in the block** (Core, `def:lattices`, the blocks
`B^n(c)` of `def:bonds`): the block of
order `l` of a point of the block `B(L y)` of a point `y` of `T^{(l+1)}` lies in the block of
order `l + 1` of `y`, the points of `B(L y)` being within `h a_l` of `y` and `(h + 1/2) a_l =
a_{l+1} / 2`. -/
theorem blockN_subset_blockN_of_mem_regB (S : SeqDom) {l : ℕ} (hl : l < S.k)
    {y : Site (nn (hS S) S.mT S.k (l + 1))} {w : Site (nn (hS S) S.mT S.k l)}
    (hw : w ∈ RegB (up (hS S) S.mT S.k l y) (hS S)) : blockN S l w ⊆ blockN S (l + 1) y := by
  obtain ⟨v, hv, rfl⟩ := hw
  intro x hx
  simp only [blockN, Set.mem_ofPred_eq] at hx ⊢
  rw [levelPoint_ofs S hl.le, levelPoint_up S hl] at hx
  have ha : 0 < sp S.L S.k l := Lattices.sp_pos S.Lpos l
  have hL : (S.L : ℝ) = 2 * (hS S : ℝ) + 1 := by exact_mod_cast L_eq S
  have hsp : sp S.L S.k (l + 1) = S.L * sp S.L S.k l := by unfold sp; rw [pow_succ]; ring
  -- the offset of the point of the block from `y` is at most `h a_l`
  set d : Fin 4 → AddCircle (ellT S.L S.mT) :=
    fun ν ↦ ((((v ν : ℤ) : ℝ) * sp S.L S.k l : ℝ) : AddCircle (ellT S.L S.mT))
  have hoff : ‖d‖ ≤ hS S * sp S.L S.k l := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν ↦
      (Lattices.norm_coe_le _).trans ?_
    have : |(v ν : ℝ)| ≤ hS S :=
      abs_le.2 ⟨by exact_mod_cast (hv ν).1, by exact_mod_cast (hv ν).2⟩
    rw [abs_mul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_right this ha.le
  calc _ ≤ _ := dist_triangle _ (levelPoint S (l + 1) y + _) _
    _ ≤ sp S.L S.k l / 2 + hS S * sp S.L S.k l :=
      add_le_add hx (by rw [dist_self_add_left]; exact hoff)
    _ = sp S.L S.k (l + 1) / 2 := by rw [hsp, hL]; ring

/-- **The sites whose blocks lie in a set are closed under the blocks** (`IsBlockClosed`, below
every scale). -/
theorem isBlockClosed_sitesWithBlocksIn (S : SeqDom) (Q : Set (Site (SequenceAverages.N0 S)))
    (J : ℕ) :
    IsBlockClosed J (sitesWithBlocksIn S Q) :=
  fun _ _ _ hy _ hw ↦ ⟨by have := hy.1; omega,
    (blockN_subset_blockN_of_mem_regB S (by have := hy.1; omega) hw).trans hy.2⟩

/-! ### The bounds of a small configuration at a lower scale -/

/-- The hypotheses of `lem:average-domain`(ii) through order `n` (`prop:relative-average-order`).
On the region of each bond of `Y` of order `j = l + 1 ≤ n`, the plaquettes of `U` are at most
`α L^{-2j}` and the form `X` is at most `t L^{-j}`. -/
def MoveBoundsOn (S : SeqDom) (n : ℕ) (Y : ∀ l, Set (Site (nn (hS S) S.mT S.k l)))
    (U : Config N (SequenceAverages.N0 S)) (X : Form1 N (SequenceAverages.N0 S)) (α t : ℝ) : Prop :=
  ∀ l < n, ∀ b ∈ Form1.bondsIn (· ∈ Y (l + 1)),
    PlaqLeOnRegion (hS S) S.mT S.k (cOf _ _ _ b.2) (l + 1) b.1 U
        (α * ((((2 * hS S + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ (l + 1)) ∧
      NormLeOnRegion (hS S) S.mT S.k (cOf _ _ _ b.2) (l + 1) b.1 X
        (t * (((2 * hS S + 1 : ℕ) : ℝ) ^ (l + 1))⁻¹)

section PlaqWith

variable {G : GaugeGroup N} {S : SeqDom} {n : ℕ} {Q : Set (Site (SequenceAverages.N0 S))}
  {U0 : Config N (SequenceAverages.N0 S)} {A'' : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}

/-- **The bounds of a small configuration hold at every lower scale**: the bounds `PlaqWith` of
a configuration small on `Q` at the scale `n` (the plaquettes at most `10α (a₀/a_n)²`,
`a_n ‖A''‖ ≤ α₁`, `a_n ‖A''‖ + a_n² ‖∇A''‖ ≤ α₁`) hold at every scale `j ≤ n`. -/
theorem PlaqWith.of_le (hP : PlaqWith G S n Q U0 A'' α α₁) (hα : 0 ≤ α) {j : ℕ} (hj : j ≤ n) :
    PlaqWith G S j Q U0 A'' α α₁ := by
  obtain ⟨hp, hl, hv, hd⟩ := hP
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLj : (S.L : ℝ) ^ j ≤ (S.L : ℝ) ^ n := pow_le_pow_right₀ hL hj
  have hLj0 : (0 : ℝ) ≤ (S.L : ℝ) ^ j := by positivity
  refine ⟨fun μ ν x h0 h1 h2 h3 ↦ (hp μ ν x h0 h1 h2 h3).trans ?_, hl, fun μ x h0 h1 ↦
    (mul_le_mul_of_nonneg_right hLj (norm_nonneg _)).trans (hv μ x h0 h1),
    fun μ μ' ν x h0 h1 h2 h3 h4 ↦ (add_le_add (mul_le_mul_of_nonneg_right hLj (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hLj0 hLj 2) (norm_nonneg _))).trans
      (hd μ μ' ν x h0 h1 h2 h3 h4)⟩
  have hq : (((S.L : ℝ) ^ 2)⁻¹) ^ n ≤ (((S.L : ℝ) ^ 2)⁻¹) ^ j :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL)) hj
  exact mul_le_mul_of_nonneg_left hq (by positivity)

/-- **The configuration `U₀` itself is small** with the bounds of `e^{iA''} U₀`: `PlaqWith` at
the form `0`. -/
theorem PlaqWith.zero (hP : PlaqWith G S n Q U0 A'' α α₁) (hα₁ : 0 ≤ α₁) :
    PlaqWith G S n Q U0 0 α α₁ :=
  ⟨hP.1, fun _ _ ↦ ⟨0, GaugeGroup.zero_mem_lie G, 0, GaugeGroup.zero_mem_lie G, by simp⟩,
    fun _ _ _ _ ↦ by simpa using hα₁,
    fun _ _ _ _ _ _ _ _ _ ↦ by simpa [Ad] using hα₁⟩

/-- The plaquettes of a small configuration on the region of a bond whose two blocks lie in `Q`
are at most `10α L^{-2n}`. -/
theorem PlaqWith.plaqLeOnRegion (hP : PlaqWith G S n Q U0 A'' α α₁) (hn : n ≤ S.k)
    {y : Site (nn (hS S) S.mT S.k n)} {μ : Fin 4} (hy : blockN S n y ⊆ Q)
    (hy' : blockN S n (y + unit _ μ) ⊆ Q) :
    PlaqLeOnRegion (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n μ U0
      (10 * α * ((((2 * hS S + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ n) := by
  have hp : PlaqBoundHS U0 Q (10 * α * (((S.L : ℝ) ^ 2)⁻¹) ^ n) :=
    fun ν ρ x hx ↦ hP.1 ν ρ x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
  rw [← L_eq S]
  exact hp.plaqLeOnRegion (img_mem_of_blocks S hn hy hy')

/-- The form of a small configuration is at most `α₁ L^{-n}` on the region of a bond whose two
blocks lie in `Q`. -/
theorem PlaqWith.normLeOnRegion (hP : PlaqWith G S n Q U0 A'' α α₁) (hn : n ≤ S.k)
    {y : Site (nn (hS S) S.mT S.k n)} {μ : Fin 4} (hy : blockN S n y ⊆ Q)
    (hy' : blockN S n (y + unit _ μ) ⊆ Q) :
    NormLeOnRegion (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n μ A''
      (α₁ * (((2 * hS S + 1 : ℕ) : ℝ) ^ n)⁻¹) := fun ρ x h0 h1 ↦ by
  have h1 := img_mem_of_blocks S hn hy hy' h1
  rw [img_add_single'] at h1
  rw [← L_eq S, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (by exact_mod_cast S.Lpos) n), mul_comm]
  exact hP.2.2.1 ρ _ (img_mem_of_blocks S hn hy hy' h0) h1

/-- The regional hypotheses of `lem:average-domain`(ii) on all bonds below the scale of a
small configuration (`lem:unit-local-field`). -/
theorem PlaqWith.moveBoundsOn (hP : PlaqWith G S n Q U0 A'' α α₁) (hα : 0 ≤ α) :
    MoveBoundsOn S n (sitesWithBlocksIn S Q) U0 A'' (10 * α) α₁ := by
  intro l hl b hb
  have hp := hP.of_le hα (Nat.succ_le_of_lt hl)
  exact ⟨hp.plaqLeOnRegion hb.1.1 hb.1.2 hb.2.2, hp.normLeOnRegion hb.1.1 hb.1.2 hb.2.2⟩

end PlaqWith

/-! ### The loops of the averages on the cone -/

/-- **The loops and the two averages on a block-closed family** (Core, `lem:average-domain`(ii),
`prop:relative-average-order`(i), `lem:unit-local-field`). Assume the plaquette and form bounds
on the region of each bond at its own scale. The loops of the holomorphic averages lie in the
ball of radius `exp (K * (α + t)) - 1`, and for sufficiently small `α, t` the averages agree on
the family through order `n`. The threshold is uniform in `n` for fixed `G`, `h ≥ 1` and
`r > 0`. The form may take arbitrary matrix values. -/
theorem exists_loopsIn_and_agreeCone_moveC [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    {h : ℕ} (hh : 1 ≤ h) {r : ℝ} (hr : 0 < r) :
    ∃ c > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ {S : SeqDom}, hS S = h → ∀ {n : ℕ}, n ≤ S.k →
      ∀ {Y : ∀ l, Set (Site (nn (hS S) S.mT S.k l))}, IsBlockClosed (n + 1) Y →
      ∀ {U : Config N (SequenceAverages.N0 S)} {X : Form1 N (SequenceAverages.N0 S)} {α t : ℝ},
      LatticeKappa.IsGField G U → 0 ≤ α → α ≤ c → 0 ≤ t → t ≤ c →
      MoveBoundsOn S n Y U X α t →
      (∀ l < n, ∀ b ∈ Form1.bondsIn (· ∈ Y (l + 1)),
        LoopsIn (Average.InBall (Real.exp (K * (α + t)) - 1))
          (Mpow (hS S) S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (AverageHolo.moveC U X) l)
          (up (hS S) S.mT S.k l b.2) b.1 (hS S)) ∧
      AgreeCone (hS S) S.mT S.k (fun _ ↦ True) (Average.InBall r) (fun W ↦ LogM (W : Mat))
        Average.logU (AverageHolo.moveC U X) (n + 1) Y := by
  obtain ⟨δ, hδ, K, hK, hloops⟩ := exists_loopsIn_inBall_Mpow_moveC G hG hh
  obtain ⟨c, hc, hrad⟩ := Real.exists_pos_forall_exp_mul_sub_one_le hK hr
  refine ⟨min δ (c / 2), lt_min hδ (half_pos hc), K, hK, ?_⟩
  intro S hSh n hn Y hY U X α t hU hα hαc ht htc hR
  refine (and_iff_left_of_imp ?_).2 ?_
  · intro hL
    have he := hrad (α + t) (by linarith [le_min_iff.mp hαc, le_min_iff.mp htc])
    exact agreeCone_inBall_of_loopsIn (Nat.succ_le_succ hn) hY fun l hl κ y hy hy' ↦
      (hL l (Nat.lt_of_succ_lt_succ hl) (κ, y) ⟨hy, hy'⟩).mono fun _ hw ↦ hw.trans he
  · intro l hl b hb
    obtain ⟨hp, hx⟩ := hR l hl b hb
    have key := hloops hSh b.1 (hl.trans_le hn) _ hU hα (le_min_iff.mp hαc).1 ht
      (le_min_iff.mp htc).1 hp hx
    rwa [← LevelsBridge.base_up _ _ _ _ _ _ l.lt_succ_self (hl.trans_le hn), baseOf_top] at key

/-- **The loops of the holomorphic averages of a small configuration lie in a ball** (Core, the
proof of `lem:unit-local-field`, `lem:average-domain`): there are `δ > 0` and `K ≥ 0`, depending
on `G` and `h`, such that for `𝐔 = e^{iA''} U₀` with the bounds `PlaqWith` on `Q` at the scale `n`
and `α + α₁ ≤ δ`, the loops of every bond of `T^{(l+1)}`, `l < n`, whose two ends have their
blocks of order `l + 1` in `Q`, lie in the ball of radius `e^{K(α + α₁)} - 1` at the holomorphic
average `M^l(𝐔)` (upstream's `Mpow` with the domain `True` and the series `LogM`). We use the
loop conclusion of `exists_loopsIn_and_agreeCone_moveC` at the fixed radius `1` with plaquette
parameter `10α` and form parameter `α₁`. The covariant differences do not enter. -/
theorem loopsIn_inBall_Mpow_moveC_of_plaqWith [NeZero N] (G : GaugeGroup N)
    [CompactSpace G.carrier] (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ (S : SeqDom), hS S = h → ∀ (n : ℕ), n ≤ S.k →
      ∀ (Q : Set (Site (SequenceAverages.N0 S))) (U0 : Config N (SequenceAverages.N0 S)),
      LatticeKappa.IsGField G U0 →
      ∀ (A'' : Form1 N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ δ →
      PlaqWith G S n Q U0 A'' α α₁ →
      ∀ l < n, ∀ (κ : Fin 4) (y : Site (nn (hS S) S.mT S.k (l + 1))), blockN S (l + 1) y ⊆ Q →
        blockN S (l + 1) (y + unit _ κ) ⊆ Q →
        LoopsIn (Average.InBall (Real.exp (K * (α + α₁)) - 1))
          (Mpow (hS S) S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Mat))
            (AverageHolo.moveC U0 A'') l) (up (hS S) S.mT S.k l y) κ (hS S) := by
  obtain ⟨c, hc, K, hK, hcone⟩ :=
    exists_loopsIn_and_agreeCone_moveC G G.isClosed_mats hh zero_lt_one
  refine ⟨c / 10, 10 * K, by positivity, by positivity, ?_⟩
  intro S hSh n hn Q U0 hU0 A'' α α₁ hα hα₁ hsmall hSW l hl κ y hy hy'
  have hL := (hcone hSh hn (isBlockClosed_sitesWithBlocksIn S Q _) hU0 (by positivity)
    (show 10 * α ≤ c by linarith) hα₁ (by linarith) (hSW.moveBoundsOn hα)).1
  have hlk := hl.trans_le hn
  exact (hL l hl (κ, y) ⟨⟨hlk, hy⟩, ⟨hlk, hy'⟩⟩).mono fun _ hw ↦
    hw.trans (sub_le_sub_right (Real.exp_le_exp.2 (by nlinarith)) 1)

/-! ### The Core's averages of a small configuration -/

/-- **The averages of a configuration small on a cube take the first branch** (Core,
`lem:unit-local-field`: "the average `M^n(𝐔)(c)` is defined", with `def:average`): for a radius
`r > 0` there is `c > 0`, depending on `G`, `h` and `r`, such that for `𝐔 = e^{iA''} U₀` with the
bounds `PlaqWith` on a set `Q` at the scale `n` (which follow from `SmallWith`,
`smallWith_plaqWith`) and `α + α₁ < c`, at every bond of `T^{(n)}` whose two ends have their blocks
of order `n` in `Q` the iterated average with the domain `‖W - 1‖ ≤ r` and the logarithm `LogM`
(the Core's `M^n` for `r = r_G`) is upstream's holomorphic average (`Vq`): the loops of the
holomorphic averages on the backward cone lie in the ball of radius `e^{K(α + α₁)} - 1 ≤ r`
and the two averages agree there (`exists_loopsIn_and_agreeCone_moveC`). At the form `A'' = 0`
(`PlaqWith.zero`) it is the statement for `U₀`. -/
theorem Mpow_inBall_moveC_eq_of_plaqWith [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier]
    (h : ℕ) (hh : 1 ≤ h) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ (n : ℕ), n ≤ S.k →
      ∀ (Q : Set (Site (SequenceAverages.N0 S))) (U0 : Config N (SequenceAverages.N0 S)),
      LatticeKappa.IsGField G U0 →
      ∀ (A'' : Form1 N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ < c →
      PlaqWith G S n Q U0 A'' α α₁ →
      ∀ (μ : Fin 4) (y : Site (nn (hS S) S.mT S.k n)), blockN S n y ⊆ Q →
        blockN S n (y + unit _ μ) ⊆ Q →
        Mpow (hS S) S.mT S.k (Average.InBall r) Average.logU (AverageHolo.moveC U0 A'') n μ y =
          Mpow (hS S) S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Mat))
            (AverageHolo.moveC U0 A'') n μ y := by
  obtain ⟨c, hc, _, _, hcone⟩ := exists_loopsIn_and_agreeCone_moveC G G.isClosed_mats hh hr
  refine ⟨c / 10, by positivity, ?_⟩
  intro S hSh n hn Q U0 hU0 A'' α α₁ hα hα₁ hsmall hSW μ y hy hy'
  have hagree := (hcone hSh hn (isBlockClosed_sitesWithBlocksIn S Q _) hU0 (by positivity)
    (show 10 * α ≤ c by linarith) hα₁ (by linarith) (hSW.moveBoundsOn hα)).2
  exact (hagree.Mpow_eq n n.lt_succ_self (μ, y) ⟨⟨hn, hy⟩, ⟨hn, hy'⟩⟩).symm

end RetainedUnit

end CoreLean
