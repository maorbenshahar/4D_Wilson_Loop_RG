module

public import CoreLean.WilsonLoop.Core.ArgumentRotation
public import CoreLean.WilsonLoop.Core.AverageDefinedGauge
public import CoreLean.WilsonLoop.Core.ComplexMinimiserNear
public import CoreLean.WilsonLoop.Core.GaugedDifference
public import CoreLean.WilsonLoop.Lattice.ConfigMove
public import CoreLean.WilsonLoop.Lattice.ConfigMoveMove

/-!
# The outer average of a gauged move — Core `lem:chain-far`

## Main statements

* `exists_outerAverageChart` supplies holomorphy in both fields and a uniform bound.
* `outerAverage_eq` removes the gauge of the preceding configuration at the two ends.

## Implementation notes

The average reads the two cells of the bond. The move reads the determining blocks
meeting them. The fields are controlled only there, even on the complex test line.

## References

Core `prop:relative-average-order`(i), (iv), `lem:gauged-bound`, `lem:gauged-covariance`,
`lem:chain-far` (“The differences of the data”).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open RetainedSmallField.SignedPerm
open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e R : ℕ} {he : e ≤ S.mT}
  [NeZero R] {D : DomainSeq S e he R} {n : ℕ} {hn : n ≤ S.k} {b : Fin 4 × Site (S.cellNum n)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable (D) in
/-- The outer average in the gauge of the common base, Core `lem:chain-far`.
`A` is the preceding field and `H` the move in this gauge. -/
def outerAverage (hn : n ≤ S.k) (b : Fin 4 × Site (S.cellNum n)) (U : Config N S.size)
    (A H : Form1 N S.size) : GLN :=
  S.complexAverage n hn (D.gaugedMove H (moveC U ((S.spacing 0 : ℂ) • A))) b.1 b.2

/-- Covariance at the two ends of the outer bond, Core `lem:gauged-covariance`.
The adjoint bound is needed only on the blocks meeting the two cells. -/
theorem outerAverage_eq {A H : Form1 N S.size} {U : Config N S.size} {w : Site S.size → GLN}
    (hc : ∀ x ∈ S.bondCells hn b, D.MoveChartAt H (moveC U ((S.spacing 0 : ℂ) • A)) x)
    (hw : ∀ x ∈ S.bondCells hn b,
      ∀ z ∈ (S.cells _ (D.toDomSeq.sc_le x)).sites ((S.cells _ (D.toDomSeq.sc_le x)).cubeOf x),
        ∀ X, ‖Ad (w z) X‖ ≤ 2 * ‖X‖) :
    D.outerAverage hn b U A H = (w ((S.cells n hn).centre b.2))⁻¹ *
      S.complexAverage n hn
        (D.gaugedMove (AdF1 w H) ((moveC U ((S.spacing 0 : ℂ) • A)).gauge w)) b.1 b.2 *
        w ((S.cells n hn).centre (b.2 + unit _ b.1)) :=
  Scales.complexAverage_eq_of_gauge_eq (fun c h ↦ (gaugedMove_gauge hc hw c h).symm)

private theorem analyticAt_moveGauge_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : E → Config N S.size} {H : E → Form1 N S.size} {z : E} {x : Site S.size}
    (hW : ∀ μ y, AnalyticAt ℂ (fun t ↦ (W t μ y : Mat)) z) (hH : AnalyticAt ℂ H z)
    (h : D.MoveChartAt (H z) (W z) x) :
    AnalyticAt ℂ (fun t ↦ (D.moveGauge (H t) (W t) x : Mat)) z := by
  unfold MoveChartAt at h
  rw [← moveC_cast_aC_smul] at h
  refine principalAdmissibleTransformation_move_analyticAt_on_determining_block D.toSeqDom .mean
    (determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0))
    (fun j hj ↦ (by omega : 4 * hS D.toSeqDom + 2 ≤ 4 * hS D.toSeqDom + 4).trans
      (RetainedInteriorAveragesStep.level_size D.toSeqDom (hj.trans_le
        (determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)).property.1)))
    (fun t ↦ (W t).cast D.size_eq_N0) (fun t ↦ Form1.cast D.size_eq_N0 (H t)) z
    (fun μ y _ _ ↦ ?_) (fun μ y _ _ ↦ ?_) h.principal _ (mem_determiningBlockOfFine _ _)
  · simp only [Config.cast_apply_eq]
    exact hW _ _
  · simp only [Form1.cast_apply_eq]
    exact hH.form1_apply _ _

/-- The local charts for a move over a complex fluctuation and its average give joint
holomorphy, Core `prop:relative-average-order` and `lem:gauged-bound`. -/
theorem analyticAt_outerAverage {U : Config N S.size} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {A H : E → Form1 N S.size} {z : E} (hA : AnalyticAt ℂ A z)
    (hH : AnalyticAt ℂ H z)
    (hc : ∀ x ∈ S.bondCells hn b, D.MoveChartAt (H z) (moveC U ((S.spacing 0 : ℂ) • A z)) x)
    (hm : S.IsAverageDefined n hn (D.gaugedMove (H z) (moveC U ((S.spacing 0 : ℂ) • A z))) b) :
    AnalyticAt ℂ (fun t ↦ (D.outerAverage hn b U (A t) (H t) : Mat)) z := by
  let W (t : E) := moveC U ((S.spacing 0 : ℂ) • A t)
  have hW (μ x) : AnalyticAt ℂ (fun t ↦ (W t μ x : Mat)) z :=
    analyticAt_moveC_apply (U := fun _ ↦ U) (fun _ _ ↦ analyticAt_const)
      (hA.fun_const_smul (c := (S.spacing 0 : ℂ))) μ x
  have hg (x) (hx : x ∈ S.bondCells hn b) :=
    analyticAt_moveGauge_pair (W := W) hW hH (hc x hx)
  refine hm.analyticAt (U := fun t ↦ D.gaugedMove (H t) (W t)) fun c hc ↦ ?_
  obtain ⟨hx, hy⟩ := mem_bondsIn.1 hc
  simp only [gaugedMove_eq_gauge, Config.gauge, Units.val_mul]
  exact ((hg _ hx).fun_mul (analyticAt_moveC_apply hW
    (hH.fun_const_smul (c := (S.spacing 0 : ℂ))) _ _)).fun_mul (hg _ hy).val_units_inv

omit [NeZero N] in
/-- The product on the two cells can be written as one small move (`lem:product`). -/
private theorem exists_product_on_cells (hG : G.LieInput) {U : Config N S.size}
    {X Y : Form1 N S.size} {r : ℝ} (hr : r ≤ 1 / 512)
    (hX : S.NormLeOnBlocks hn b X r) (hY : S.NormLeOnBlocks hn b Y r)
    (hL : ∀ c ∈ bondsIn (S.bondCells hn b), X c.1 c.2 ∈ G.lieC ∧ Y c.1 c.2 ∈ G.lieC) :
    ∃ Z : Form1 N S.size, S.NormLeOnBlocks hn b Z (3 * r) ∧
      (∀ c ∈ bondsIn (S.bondCells hn b), Z c.1 c.2 ∈ G.lieC) ∧
      EqOnBondsIn (S.bondCells hn b) (moveC (moveC U X) Y) (moveC U Z) := by
  have h (μ x) (hx : x ∈ S.bondCells hn b) (hy : x + unit _ μ ∈ S.bondCells hn b) :
      ‖Y μ x‖ + ‖X μ x‖ ≤ 1 / 256 := by
    have h₁ : 1 ≤ (S.L : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast S.L_pos)
    refine (le_mul_of_one_le_left (by positivity) h₁).trans ?_
    rw [mul_add]
    exact (add_le_add (hY μ x hx hy) (hX μ x hx hy)).trans (by linarith)
  refine ⟨fun μ x ↦ psi (Y μ x) (X μ x), ?_, ?_, ?_⟩
  · intro μ x hx hy
    refine (mul_le_mul_of_nonneg_left (norm_psi_le_mul ((h μ x hx hy).trans (by norm_num)))
      (by positivity : 0 ≤ (S.L : ℝ) ^ n)).trans ?_
    rw [mul_left_comm, mul_add]
    linarith only [hY μ x hx hy, hX μ x hx hy]
  · intro c hc
    exact psi_mem hG (hL c hc).2 (hL c hc).1
      ((h _ _ (mem_bondsIn.1 hc).1 (mem_bondsIn.1 hc).2).trans_lt (by norm_num))
  · intro c hc
    simp only [moveC, ← mul_assoc, (LatticeKappa.expU_mul_expU_of_add_le
      (h _ _ (mem_bondsIn.1 hc).1 (mem_bondsIn.1 hc).2)).1]

omit [NeZero N] in
/-- A field in the polydisc of `lem:gauged-bound` on a set of blocks. -/
def InBlockDisc (D : DomainSeq S e he R) (G : GaugeGroup N) (Y : Finset (Site S.size))
    (r : ℝ) (A : Form1 N S.size) : Prop :=
  ∀ c ∈ bondsIn Y, A c.1 c.2 ∈ G.lieC ∧ D.spacingAt c.2 * ‖A c.1 c.2‖ ≤ r

/-- The geometric and plaquette hypotheses of `lem:chain-far` on an outer bond.
Take `Y` to be the union of the determining blocks meeting the two cells. -/
structure OuterPatch (D : DomainSeq S e he R) (hn : n ≤ S.k) (b : Fin 4 × Site (S.cellNum n))
    (Y : Finset (Site S.size)) (U : GField G S.size) (r : ℝ) : Prop where
  blocks : ∀ x ∈ S.bondCells hn b, D.blockSites (D.blockPoint x) ⊆ Y
  layer : S.bondCells hn b ⊆ D.Ω n
  cells : S.PlaqLeOnBlocks hn b U r
  plaq : ∀ x ∈ S.bondCells hn b, ∀ q ∈ plaquettesIn (D.blockSites (D.blockPoint x)),
    (plaqDev U q : ℝ) ≤ r * (S.spacing 0 / D.spacingAt x) ^ 2

variable {Y : Finset (Site S.size)} {r : ℝ} {U : GField G S.size}

omit [NeZero N] in
theorem OuterPatch.subset (h : D.OuterPatch hn b Y U r) : S.bondCells hn b ⊆ Y :=
  fun x hx ↦ h.blocks x hx (mem_blockSites_blockPoint x)

omit [NeZero N] [NeZero R] in
theorem InBlockDisc.mono {A : Form1 N S.size} (h : D.InBlockDisc G Y r A) {s : ℝ} (hrs : r ≤ s) :
    D.InBlockDisc G Y s A := fun c hc ↦ ⟨(h c hc).1, (h c hc).2.trans hrs⟩

omit [NeZero N] in
private theorem InBlockDisc.cells {A : Form1 N S.size} (h : D.InBlockDisc G Y r A)
    (hY : D.OuterPatch hn b Y U r) :
    S.NormLeOnBlocks hn b ((S.spacing 0 : ℂ) • A) r := by
  refine Scales.normLeOnBlocks_spacing_smul_iff.2 fun μ x hx hz ↦ ?_
  have hs : S.spacing n ≤ D.spacingAt x :=
    S.spacing_monotone ((D.toDomSeq.mem_iff x n).1 (D.mem_toDomSeq_Ω.2 (hY.layer hx)))
  exact (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans
    (h (μ, x) (mem_bondsIn.2 ⟨hY.subset hx, hY.subset hz⟩)).2

omit [NeZero N] in
/-- Restriction to one determining block, at its own spacing. -/
theorem InBlockDisc.block {A : Form1 N S.size} (h : D.InBlockDisc G Y r A)
    {p : BPt D.toSeqDom} (hp : D.blockSites p ⊆ Y) :
    ∀ c ∈ bondsIn (D.blockSites p),
      A c.1 c.2 ∈ G.lieC ∧ S.spacing p.val.1 * ‖A c.1 c.2‖ ≤ r := by
  intro c hc
  obtain ⟨hx, hz⟩ := mem_bondsIn.1 hc
  rw [← sc_eq_of_mem_blockSites hx]
  exact h c (mem_bondsIn.2 ⟨hp hx, hp hz⟩)

/-- At small inputs the move chart holds throughout the two cells and its gauge is small.
Core `lem:gauged-bound` applied in the determining blocks. -/
private theorem exists_outer_move_chart (G : GaugeGroup N)
    [CompactSpace G.carrier] (L : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∀ {S : Scales}, S.L = L → ∀ {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
      {D : DomainSeq S e he R} {n : ℕ} {hn : n ≤ S.k} {b : Fin 4 × Site (S.cellNum n)}
      {Y : Finset (Site S.size)} {U : GField G S.size} {r : ℝ}, 0 ≤ r → r ≤ s →
      D.OuterPatch hn b Y U r → ∀ {A H}, D.InBlockDisc G Y r A → D.InBlockDisc G Y r H →
      ∀ x ∈ S.bondCells hn b, D.MoveChartAt H (moveC U.toConfig ((S.spacing 0 : ℂ) • A)) x ∧
        ‖(D.moveGauge H (moveC U.toConfig ((S.spacing 0 : ℂ) • A)) x : Mat) - 1‖ ≤ 1 / 4 := by
  obtain ⟨s, hs, hc⟩ := exists_moveChartAt G L
  obtain ⟨t, C, ht, hC, hg⟩ := exists_anchorBound_relativeGauge G L
  have hC₀ : 0 < C := by linarith
  refine ⟨min s (min t (1 / 4 / C)), by positivity, ?_⟩
  intro S hS e R he _ D n hn b Y U r hr hrs h A H hA hH x hx
  obtain ⟨hs', ht', hrC⟩ := (show r ≤ s ∧ r ≤ t ∧ r ≤ 1 / 4 / C by
    simpa only [le_min_iff] using hrs)
  let p := D.blockPoint x
  have hx' : x ∈ D.blockSites p := mem_blockSites_blockPoint x
  have hj := sc_eq_of_mem_blockSites hx'
  have hp (v : ℝ) (hv : r ≤ v) (q) (hq : q ∈ plaquettesIn (D.blockSites p)) :
      (plaqDev U q : ℝ) ≤ v * (S.spacing 0 / S.spacing p.val.1) ^ 2 := by
    rw [← hj]
    exact (h.plaq x hx q hq).trans (mul_le_mul_of_nonneg_right hv (sq_nonneg _))
  have hH' := hH.block (h.blocks x hx)
  refine ⟨hc hS D U A H _ p.2.1 _ x hx' hj (hp s hs') ((hA.mono hs').block (h.blocks x hx))
    (fun c hc ↦ (hH' c hc).2.trans hs'), ?_⟩
  have k := (hg hS D p U A H r hr ht' (hp t ht') ((hA.mono ht').block (h.blocks x hx))
    (fun c hc ↦ (hH' c hc).2)).2 x hx'
  rw [moveGauge_eq_relativeGauge, ← expMul_eq_moveC, ← expMul_eq_moveC]
  exact k.1.trans ((le_div_iff₀' hC₀).1 hrC)

/-- The polydisc for the outer average, uniform in the order of the bond. Its last
condition is joint analyticity in the full spaces of forms, even in directions
unrestricted off the patch. Core `lem:chain-far`. -/
def HasOuterAverageChart (G : GaugeGroup N) (L : ℕ) (r : ℝ) : Prop :=
  ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
    {D : DomainSeq S e he R} {n : ℕ} {hn : n ≤ S.k} {b : Fin 4 × Site (S.cellNum n)}
    {Y : Finset (Site S.size)} {U : GField G S.size}, D.OuterPatch hn b Y U r →
    ∀ {A H}, D.InBlockDisc G Y r A → D.InBlockDisc G Y r H →
      (∀ x ∈ S.bondCells hn b, D.MoveChartAt H (moveC U.toConfig ((S.spacing 0 : ℂ) • A)) x) ∧
      ‖(D.outerAverage hn b U.toConfig A H : Mat)‖ ≤ 3 ∧
      AnalyticAt ℂ (fun q : Form1 N S.size × Form1 N S.size ↦
        (D.outerAverage hn b U.toConfig q.1 q.2 : Mat)) (A, H)

/-- **The bounded holomorphic outer average**, Core `lem:chain-far`. The radius depends
only on `L` and `G`. The proof first composes the two moves on the cells, then uses
`prop:relative-average-order` with the two end gauges from `lem:gauged-bound`. -/
theorem exists_outerAverageChart [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ r : ℝ, 0 < r ∧ HasOuterAverageChart G L r := by
  by_cases hL : 1 ≤ L / 2
  swap
  · exact ⟨1, one_pos, fun {S} hS ↦ absurd S.three_le_L (by omega)⟩
  obtain ⟨s, hs, hg⟩ := exists_outer_move_chart G L
  obtain ⟨t, ht, hd⟩ := exists_isAverageDefined_gauge_moveC (G := G) hL
  obtain ⟨u, hu, K, hK, hk⟩ := exists_isAverageExponent (N := N) G.isClosed_mats hL
  obtain ⟨v, hv, hv'⟩ := exists_fieldAverage_eq_complexAverage G.isLogRadius_logRadius hL
  let r := min (min s (1 / 512)) (min (min (t / 3) (u / 3)) (min v (1 / (24 * (K + 1)))))
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨⟨hrs, hr₀⟩, ⟨hrt, hru⟩, hrv, hrK⟩ :=
    (show (r ≤ s ∧ r ≤ 1 / 512) ∧ (r ≤ t / 3 ∧ r ≤ u / 3) ∧
      r ≤ v ∧ r ≤ 1 / (24 * (K + 1)) by simpa only [le_min_iff] using
        (show r ≤ min (min s (1 / 512))
          (min (min (t / 3) (u / 3)) (min v (1 / (24 * (K + 1))))) from le_rfl))
  rw [le_div_iff₀ (by positivity)] at hrK
  refine ⟨r, hr, ?_⟩
  intro S hS hm e R he _ D n hn b Y U hY A H hA hH
  have hrad : S.blockRadius = L / 2 := by have := S.L_eq_two_mul_blockRadius_add_one; omega
  have hc := hg hS hr.le hrs hY hA hH
  have hc' := fun x hx ↦ (hc x hx).1
  refine ⟨hc', ?_⟩
  obtain ⟨Z, hZ, hZl, heq⟩ := exists_product_on_cells (U := U.toConfig) hG hr₀
    (hA.cells hY) (hH.cells hY) fun c hc ↦ by
      have hcY := mem_bondsIn.2 ⟨hY.subset (mem_bondsIn.1 hc).1, hY.subset (mem_bondsIn.1 hc).2⟩
      exact ⟨(G.lieCSubmodule hG).smul_mem _ (hA c hcY).1,
        (G.lieCSubmodule hG).smul_mem _ (hH c hcY).1⟩
  let W := moveC U.toConfig ((S.spacing 0 : ℂ) • A)
  let g := D.moveGauge H W
  have he : EqOnBondsIn (S.bondCells hn b) (D.gaugedMove H W) ((moveC U.toConfig Z).gauge g) := by
    rw [gaugedMove_eq_gauge]
    intro c hc
    simp only [Config.gauge, g, W, heq c hc]
  have hdef := (Scales.isAverageDefined_congr he).2
    (hd hrad hm hr.le (by linarith) (by linarith) hY.cells hZl hZ g fun x hx ↦ (hc x hx).2)
  refine ⟨?_, analyticAt_outerAverage (U := U.toConfig) (A := Prod.fst) (H := Prod.snd)
    analyticAt_fst analyticAt_snd hc' hdef⟩
  have hbase : ‖(S.complexAverage n hn U.toConfig b.1 b.2 : Mat)‖ ≤ 1 := by
    rw [← hv' hrad hr.le hrv hY.cells]
    exact (CStarRing.norm_of_mem_unitary (G.unitary _ (Subtype.prop _))).le
  have hav := hk hrad hm hr.le (by linarith) (by linarith) hY.cells hZl hZ
  have hnear := hav.norm_complexAverage_gauge_sub_le hbase
    (hc _ (S.centre_mem_bondCells_left hn b)).2 (hc _ (S.centre_mem_bondCells_right hn b)).2
    (by linarith) le_rfl
  unfold outerAverage
  rw [Scales.complexAverage_congr he]
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hnear hbase).trans (by norm_num))

end CoreLean.WilsonLoop.DomainSeq
