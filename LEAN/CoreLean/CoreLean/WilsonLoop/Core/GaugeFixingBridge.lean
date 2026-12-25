module

public import CoreLean.RemP
public import CoreLean.WilsonLoop.Core.MeanTransportBridge
public import CoreLean.WilsonLoop.Core.StepWeights
public import CoreLean.WilsonLoop.Core.TorusDeterminingSet
public import CoreLean.WilsonLoop.Core.TorusFluctIntegral

/-!
# The gauge-fixing function of upstream's step, and ours

The exponent of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`eq:fluctuation-weight`) contains the gauge-fixing function of `eq:gauge-fixing-function`,
`𝐆(𝖯, V) = Σ_{y ∈ 𝖯} Σ_{x ∈ B¹(y), x ≠ y} (1 - re tr V(y, x))`, at `𝖯 = Γ_{n+1}` and the moved field
`V = e^{iB'} V^{(n)}`.  Both formalisations have it:

* upstream (`CoreLean/RemP.lean`) `RetainedUnit.gaugeFix S n V^{(n)} B'`, holomorphic in `B'`, in
  the *relative* transports `(e^{iB'} V^{(n)})(y, x) · V^{(n)}(y, x)⁻¹`;
* ours (`Core/StepWeights.lean`) `TransportRule.gaugeFixingFunction` for the mean rule, a real
  function of the moved field, in its transports `(e^{iB'} V^{(n)})(y, x)` as in the Core.

The two agree at the background `U_{n+1}` of a step because it is in the axial gauge of the mean
transports (`def:step-setting`(iii), `def:axial-gauge`): the transports `V^{(n)}(y, x)` of its
average `V^{(n)} = M^n(U_{n+1})` in the blocks of the points `y` of `Γ_{n+1}` are `1`.

## Main statements

* `CoreLean.RetainedGaugedBound.trans_averaged_eq_one`: **the transports of `V^{(n)}` in the blocks
  of `Γ_{n+1}` are `1`** for a configuration in upstream's axial gauge.
* `CoreLean.RetainedUnit.gaugeFix_averaged`: there upstream's `gaugeFix` is a sum over the
  transports of the moved configuration itself.
* `CoreLean.WilsonLoop.DomainSeq.sum_offCentrePoints_layer`: a sum over the points of the blocks of
  `Γ_{n+1}` but the centres, in upstream's coordinates of the blocks.
* `CoreLean.WilsonLoop.DomainSeq.gaugeFix_averaged_eq_gaugeFixingFunction`: **upstream's `gaugeFix`
  is our `gaugeFixingFunction`** at `𝖯 = Γ_{n+1}`, for every sequence of domains;
  `CoreLean.WilsonLoop.gaugeFix_averaged_eq_torusGaugeFixing`: on the torus it is
  `torusGaugeFixing`.

## Implementation notes

* Our rule `TransportRule.mean` is the mean transport on the domain of the mean only
  (`TransportRule.mean_transport_of_meanDomain`), so that the comparison asks that the moved field
  lies in it at the points it reads.  Upstream's side has no such condition, its `trans` being
  total.

## References

* Core, `eq:gauge-fixing-function`, `def:axial-gauge`, `def:step-setting`(iii),
  `def:fluctuation-remainder`, `eq:fluctuation-weight`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceIndex SequenceAverages MultiscaleAverages RelativeAverage BlockPaths
  LatticePaths RetainedGauge RetainedGaugedBound RetainedInteriorParentChain

variable {N : ℕ}

/-! ### The relative transports in the axial gauge -/

/-- **In the axial gauge the transports of `V^{(n)}` in the blocks of `Γ_{n+1}` are trivial** (Core,
`def:axial-gauge`, `def:step-setting`(iii)): if `U` satisfies upstream's axial equations of the mean
transports on every determining block, the mean transport of its average `M^n(U)` from a point `y`
of `Γ_{n+1}` to every point of the block `B¹(y)` is `1`.  The point `y` is a point of the
determining set of the scale `n + 1`, and the equations hold at the levels below it. -/
theorem RetainedGaugedBound.trans_averaged_eq_one {S : SeqDom}
    {U : Config N (SequenceAverages.N0 S)} (hU : ∀ p : BPt S, AxialOnBlock S p U) {n : ℕ}
    (hn : n < S.k) {y : Site (nn (hS S) S.mT S.k (n + 1))}
    (hy : levelPoint S (n + 1) y ∈ S.Γ (n + 1)) (x : Pts (hS S)) :
    trans (averaged S U n) (up (hS S) S.mT S.k n y) (hS S) x = 1 := by
  have h := RetainedVariational.inAxialGauge_oneC_of_axialOnBlock S U hU
    ⟨(n + 1, levelPoint S (n + 1) y), hn, hy⟩ n n.lt_succ_self y
    (S.mem_Δy.2 ⟨cell_self S _ _,
      SFBounds.T_zero_of_mem S (levelPoint_mem_lattice S hn _)⟩) x
  rw [averaged_oneC] at h
  exact h.trans (trans_oneC _ _ _)

/-- **The gauge-fixing function of upstream's step in the axial gauge** (Core,
`eq:gauge-fixing-function`, `def:axial-gauge`): at the average `V^{(n)}` of a configuration in the
axial gauge the relative transports are those of the moved configuration
(`trans_averaged_eq_one`). -/
theorem RetainedUnit.gaugeFix_averaged [NeZero N] {S : SeqDom}
    {U : Config N (SequenceAverages.N0 S)} (hU : ∀ p : BPt S, AxialOnBlock S p U) {n : ℕ}
    (hn : n < S.k) (B : Form1 N (nn (hS S) S.mT S.k n)) :
    open Classical in
    RetainedUnit.gaugeFix S n (averaged S U n) B =
      ∑ y ∈ Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) ↦
          levelPoint S (n + 1) y ∈ S.Γ (n + 1)),
        ∑ x ∈ Finset.univ.filter fun x : Pts (hS S) ↦ offP (hS S) x ≠ 0,
          aTerm (trans (AverageHolo.moveC (averaged S U n) B) (up (hS S) S.mT S.k n y) (hS S)
            x) := by
  classical
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [gaugeTerm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [trans_averaged_eq_one hU hn (Finset.mem_filter.1 hy).2, _root_.inv_one, mul_one]

namespace WilsonLoop

/-! ### The points of the blocks in upstream's coordinates -/

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R]
  {n : ℕ} (hn : n + 1 ≤ S.k)

/-- **The points of the blocks of `Γ_{n+1}` but the centres, in upstream's coordinates** (Core,
`eq:gauge-fixing-function`): a sum over the points `x ≠ y` of the blocks `B¹(y)`, `y ∈ Γ_{n+1}`,
of a function of upstream's parent and block coordinates is the sum over the points `y` of
upstream's `Γ_{n+1}` and the points of upstream's block but its centre. -/
theorem sum_offCentrePoints_layer {M : Type*} [AddCommMonoid M]
    (f : Site (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k (n + 1)) → Pts (hS D.toSeqDom) → M) :
    open Classical in
    ∑ z ∈ S.offCentrePoints n hn (D.layer (n + 1) hn),
        f (parent D.toSeqDom n (z.cast (D.cellNum_eq_nn (by omega))))
          (parentCoordinate D.toSeqDom n (z.cast (D.cellNum_eq_nn (by omega)))) =
      ∑ y ∈ Finset.univ.filter (fun y ↦
          levelPoint D.toSeqDom (n + 1) y ∈ D.toSeqDom.Γ (n + 1)),
        ∑ x ∈ Finset.univ.filter fun x : Pts (hS D.toSeqDom) ↦ offP (hS D.toSeqDom) x ≠ 0,
          f y x := by
  classical
  have hn' : n ≤ S.k := by omega
  -- a point is one of the sum iff its parent and its coordinates are
  have hmem (z : Site (S.cellNum n)) : z ∈ S.offCentrePoints n hn (D.layer (n + 1) hn) ↔
      levelPoint D.toSeqDom (n + 1) (parent D.toSeqDom n (z.cast (D.cellNum_eq_nn hn'))) ∈
          D.toSeqDom.Γ (n + 1) ∧
        offP (hS D.toSeqDom) (parentCoordinate D.toSeqDom n (z.cast (D.cellNum_eq_nn hn'))) ≠
          0 := by
    rw [Scales.mem_offCentrePoints, D.parent_cast hn, D.parentCoordinate_cast hn]
    refine and_congr (D.levelPoint_cast_mem_Γ_iff hn _).symm (not_congr ?_)
    rw [show offP (hS D.toSeqDom) (S.blockPt hn z) = S.axialOffset hn z from S.offP_blockPt hn z]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · funext μ
      simp [Scales.axialOffset, h]
    · conv_rhs => rw [← S.ofs_axialOffset hn z, h, ofs_zero]
  -- the point of given parent and coordinates
  have hback (z : Site (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)) :
      ofs (up (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n (parent D.toSeqDom n z))
        (offP (hS D.toSeqDom) (parentCoordinate D.toSeqDom n z)) = z := by
    obtain ⟨z, rfl⟩ := Site.cast_surjective (D.cellNum_eq_nn hn') z
    rw [D.up_parent_cast hn, D.parentCoordinate_cast hn, ← Site.cast_ofs]
    exact congrArg _ (S.ofs_offP_blockPt hn z)
  rw [Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun z _ ↦ ⟨parent D.toSeqDom n (z.cast (D.cellNum_eq_nn hn')),
      parentCoordinate D.toSeqDom n (z.cast (D.cellNum_eq_nn hn'))⟩)
    (fun p _ ↦ (ofs (up (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n p.1)
      (offP (hS D.toSeqDom) p.2)).cast (D.cellNum_eq_nn hn').symm)
    (fun z hz ↦ ?_) (fun p hp ↦ ?_) (fun z _ ↦ ?_) (fun p _ ↦ ?_) fun _ _ ↦ rfl
  · obtain ⟨h₁, h₂⟩ := (hmem z).1 hz
    exact Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h₂⟩⟩
  · rw [hmem, Site.cast_cast, Site.cast_rfl, parent_of_child D.toSeqDom hn _ _ (offP_inM _ _),
      parentCoordinate_child D.toSeqDom hn]
    obtain ⟨h₁, h₂⟩ := Finset.mem_sigma.1 hp
    exact ⟨(Finset.mem_filter.1 h₁).2, (Finset.mem_filter.1 h₂).2⟩
  · simp only [hback, Site.cast_symm_cast]
  · refine Sigma.ext ?_ ?_
    · simp only [Site.cast_cast, Site.cast_rfl]
      exact parent_of_child D.toSeqDom hn _ _ (offP_inM _ _)
    · simp only [Site.cast_cast, Site.cast_rfl]
      exact heq_of_eq (parentCoordinate_child D.toSeqDom hn _ _)

variable [NeZero N] {G : GaugeGroup N} {r : ℝ}

/-- **Upstream's gauge-fixing function of a step is ours** (Core, `eq:gauge-fixing-function` at
`𝖯 = Γ_{n+1}`, `def:axial-gauge`, `def:step-setting`(iii)): let `U` be a configuration in upstream's
axial gauge of the mean transports, `V^{(n)} = M^n(U)` its average, and `W` a gauge field of
`T^{(n)}` which is the move `e^{iB} V^{(n)}` of it, read on upstream's lattice.  If `W` lies in the
domain of the mean at the points of the blocks of `Γ_{n+1}` but the centres, upstream's
`gaugeFix S n V^{(n)} B` is the gauge-fixing function `𝐆(Γ_{n+1}, W)` of the mean rule. -/
theorem gaugeFix_averaged_eq_gaugeFixingFunction (hr : G.IsLogRadius r) (hG : G.LieInput)
    {U : Config N (SequenceAverages.N0 D.toSeqDom)} (hU : ∀ p, AxialOnBlock D.toSeqDom p U)
    {W : GField G (S.cellNum n)} {B : Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)}
    (hW : W.toConfig.cast (D.cellNum_eq_nn (by omega)) =
      AverageHolo.moveC (averaged D.toSeqDom U n) B)
    (hD : ∀ z ∈ S.offCentrePoints n hn (D.layer (n + 1) hn),
      S.MeanDomain hn (GaugeGroup.meanRadiusOf r) W.toConfig z) :
    RetainedUnit.gaugeFix D.toSeqDom n (averaged D.toSeqDom U n) B =
      ((TransportRule.mean S hr hG).gaugeFixingFunction n hn (D.layer (n + 1) hn) W : ℝ) := by
  classical
  rw [RetainedUnit.gaugeFix_averaged hU hn, ← hW, ← D.sum_offCentrePoints_layer hn fun y x ↦
    aTerm (trans (W.toConfig.cast (D.cellNum_eq_nn (by omega)))
      (up (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n y) (hS D.toSeqDom) x),
    TransportRule.gaugeFixingFunction, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have h : trans (W.toConfig.cast (D.cellNum_eq_nn (by omega)))
      (up (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n
        (parent D.toSeqDom n (z.cast (D.cellNum_eq_nn (by omega)))))
      (hS D.toSeqDom) (parentCoordinate D.toSeqDom n (z.cast (D.cellNum_eq_nn (by omega)))) =
        (TransportRule.mean S hr hG).transport n hn W z :=
    (D.meanTrans_eq_blockTransport_parent hn W.toConfig z).symm.trans
      (TransportRule.mean_transport_of_meanDomain hr hG hn (hD z hz)).symm
  rw [h, aTerm, ntr_reW_of_unitary _ (G.unitary _ (Subtype.prop _)), Complex.ofReal_sub,
    Complex.ofReal_one]

end DomainSeq

/-- **Upstream's gauge-fixing function of a step on the torus is `torusGaugeFixing`** (Core,
`eq:gauge-fixing-function`, `eq:fluctuation-weight`; `gaugeFix_averaged_eq_gaugeFixingFunction` on
the torus sequence of the order `n + 1`, whose layer `Γ_{n+1}` is `T^{(n+1)}`): for a configuration
`U` in upstream's axial gauge of the mean transports, if the field `torusMovedField g W A` is the
move `e^{iB} V^{(n)}` of the average of `U` and lies in the domain of the mean, upstream's
`gaugeFix` at `B` is `𝐆(Γ_{n+1}, e^{iB'(gA)} V^{(n)})`. -/
theorem gaugeFix_averaged_eq_torusGaugeFixing [NeZero N] {G : GaugeGroup N}
    [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} [NeZero R] {a₀v a₁v : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k}
    {U : Config N (SequenceAverages.N0 (DomainSeq.torus S e he R (n + 1) hn).toSeqDom)}
    (hU : ∀ p, AxialOnBlock (DomainSeq.torus S e he R (n + 1) hn).toSeqDom p U) {g : ℝ}
    {W : GField G (S.cellNum (n + 1))} {A : TorusFluct hG S e he R n hn}
    {B : Form1 N (nn (hS (DomainSeq.torus S e he R (n + 1) hn).toSeqDom)
      (DomainSeq.torus S e he R (n + 1) hn).toSeqDom.mT
      (DomainSeq.torus S e he R (n + 1) hn).toSeqDom.k n)}
    (hW : (torusMovedField hr hG S e he R a₀v a₁v n hn g W A).toConfig.cast
        ((DomainSeq.torus S e he R (n + 1) hn).cellNum_eq_nn (by omega)) =
      AverageHolo.moveC (averaged (DomainSeq.torus S e he R (n + 1) hn).toSeqDom U n) B)
    (hD : ∀ z, S.MeanDomain hn (GaugeGroup.meanRadiusOf r)
      (torusMovedField hr hG S e he R a₀v a₁v n hn g W A).toConfig z) :
    RetainedUnit.gaugeFix (DomainSeq.torus S e he R (n + 1) hn).toSeqDom n
        (averaged (DomainSeq.torus S e he R (n + 1) hn).toSeqDom U n) B =
      (torusGaugeFixing hr hG S e he R a₀v a₁v n hn g W A : ℝ) := by
  rw [DomainSeq.gaugeFix_averaged_eq_gaugeFixingFunction _ hn hr hG hU hW fun z _ ↦ hD z,
    torusGaugeFixing, DomainSeq.torus_layer_self]

end WilsonLoop

end CoreLean
