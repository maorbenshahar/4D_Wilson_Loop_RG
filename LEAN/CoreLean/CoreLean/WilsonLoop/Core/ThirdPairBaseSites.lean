module

public import CoreLean.WilsonLoop.Core.ArgumentRotation
public import CoreLean.WilsonLoop.Core.AxialGaugeBlock
public import CoreLean.WilsonLoop.Core.ChainAtPair
public import CoreLean.WilsonLoop.Core.ChainBaseGauge
public import CoreLean.WilsonLoop.Core.ChainCollars
public import CoreLean.WilsonLoop.Core.ThirdPairBaseBounds
public import CoreLean.WilsonLoop.Core.ThirdPairBaseCentres

/-!
# The transformation of the third pair to a base, at the sites

Core, `prop:third-pair-base`, "The transformation at the sites".  The configuration `W^♭ = R^{u^♭}`
of the base is the transform `c₁^g` of the third configuration by `g = u^♭t`, and `g` is near the
identity at the centres of the blocks.  As `c₁` is in the axial gauge, `g⁻¹` follows the transports
of the averages of `W^♭`, which is a small move of the gauge field `U^♭` in the axial gauge, and so
`g` is near the identity at all the sites (`eq:third-base-site-bound`).

## Main statements

* `DomainSeq.exists_anchorBound_of_axialOnBlock_gauge`: a transformation which takes a small move of
  a field in the axial gauge to the axial gauge is near the identity on a block if it is so at the
  point of the determining set.
* `ThirdPairData.exists_anchorBound_mul_gauge`: `eq:third-base-site-bound` for sequences of domains.
* `Label.le_sc_labelSeqOn`: the layers of the localised sequence of a label away from the boundary.
* `Label.IsThirdPairOperation.exists_anchorBound_axialGaugeAt_mul_gauge`: `eq:third-base-site-bound`
  for the third pair of an operation and a second operation of a lower order.

## Implementation notes

* **The adjoint action of `g`.**  The covariance of the averages under a complex gauge
  transformation asks that its adjoint action is bounded.  Here this follows from the bound of
  `eq:third-base-centre-bound`, which holds for the product `st` at all sites of the domain, not at
  the centres only.
* **The layers.**  The third configuration is in the axial gauge of the sequence of the *label*,
  localised to `Y₁` (`def:chain-pair`(v)).  The Core compares the layers of the second operation
  with the old sequence of the first one, whose domains are larger; the argument needs, and the
  statement asks for, the comparison with the sequence of the label.

## References

* Core, `prop:third-pair-base`, `eq:third-base-site-bound`, `lem:gauged-bound`, `def:chain-pair`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa SmallFieldBlocks

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace DomainSeq

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
  RetainedAdmissiblePair PairConcrete AverageHolo RelativeAverage RetainedGaugedBound

/-- **A transformation into the axial gauge is near the identity on a block if it is so at the point
of the determining set** (Core, the proof of `prop:third-pair-base`, "The transformation at the
sites", by `lem:gauged-bound`): there are `ρ > 0` and `K ≥ 1`, depending on `G` and `L` only, such
that for a gauge field `U` in the axial gauge with `|U(∂p) - 1| ≤ ρ (a₀/a_j)²` on a block of the
scale `a_j`, for `W = e^{ia₀A}U` there with `a_j|A| ≤ t ≤ ρ`, and for a transformation `q` with
`W^q` in the axial gauge, whose adjoint action is at most doubling and with
`‖q(y)^{±1} - 1‖ ≤ δ ≤ 1` at the point `y` of the determining set, `‖q^{±1} - 1‖ ≤ K (δ + t)` on the
block. -/
theorem exists_anchorBound_of_axialOnBlock_gauge (G : GaugeGroup N) [CompactSpace G.carrier]
    (L : ℕ) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] (D : DomainSeq S e he R) (p : BPt D.toSeqDom) (U : GField G S.size)
      (A : Form1 N S.size) (W : Config N S.size) (q : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ)
      (t δ : ℝ), 0 ≤ t → t ≤ ρ → δ ≤ 1 →
      AxialOnBlock D.toSeqDom p (U.toConfig.cast D.size_eq_N0) →
      (∀ q ∈ plaquettesIn (D.blockSites p),
        (plaqDev U q : ℝ) ≤ ρ * (S.spacing 0 / S.spacing p.val.1) ^ 2) →
      (∀ b ∈ bondsIn (D.blockSites p), S.spacing p.val.1 * ‖A b.1 b.2‖ ≤ t) →
      EqOnBondsIn (D.blockSites p) W (expMul (S.spacing 0 : ℂ) A U.toConfig) →
      (∀ x ∈ D.blockSites p, ∀ X, ‖Ad (q x) X‖ ≤ 2 * ‖X‖) →
      AxialOnBlock D.toSeqDom p ((W.gauge q).cast D.size_eq_N0) →
      ∀ x ∈ D.blockSites p, AnchorBound (q (bc D.toDomSeq x)) δ →
        AnchorBound (q x) (K * (δ + t)) := by
  obtain ⟨ρ₁, C₁, hρ₁, -, h₁⟩ := exists_anchorBound_relativeGauge G L
  obtain ⟨ρ₂, C₂, hρ₂, hC₂, h₂⟩ := exists_anchorBound_argumentGauge G L
  have hC₀ : 0 < C₂ := by linarith
  refine ⟨min ρ₁ (min ρ₂ (1 / C₂)), 2 * C₂, by positivity, by linarith, ?_⟩
  intro S hS e he R _ D p U A W q t δ ht htρ hδ hU hP hA hW hq hax x hx hy
  simp only [le_min_iff] at htρ
  have hP' (ρ' : ℝ) (h : min ρ₁ (min ρ₂ (1 / C₂)) ≤ ρ') (q)
      (hq : q ∈ plaquettesIn (D.blockSites p)) :
      (plaqDev U q : ℝ) ≤ ρ' * (S.spacing 0 / S.spacing p.val.1) ^ 2 :=
    (hP q hq).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  -- the transports of `W` are in their charts
  have hchart := (h₁ hS D p U 0 A t ht htρ.1 (hP' ρ₁ (min_le_left _ _))
    (fun b _ ↦ ⟨G.lie_subset_lieC G.zero_mem_lie, by simpa using hρ₁.le⟩) hA).1
  rw [expMul_zero_left] at hchart
  -- so `q` follows them
  have hax' : AxialOnBlock D.toSeqDom p
      (((expMul (S.spacing 0 : ℂ) A U.toConfig).gauge q).cast D.size_eq_N0) :=
    axialOnBlock_congr hax (agreesOnDeterminingBlock_cast fun b hb ↦ by
      simp only [Config.gauge, hW b hb])
  have hfol := (axialOnBlock_gauge_iff (fun j hj ↦ (hchart j hj).2) hq).1 hax'
  have harg := h₂ hS D p U A _ t ht htρ.2.1 hU
    (hP' ρ₂ ((min_le_right _ _).trans (min_le_left _ _))) hA (fun _ _ ↦ rfl) x hx
  rw [hfol.eq_mul_argumentGauge hx]
  have hCt : C₂ * t ≤ 1 := by
    have := (le_div_iff₀ hC₀).1 htρ.2.2
    linarith
  refine (hy.mul harg hδ hCt).mono ?_
  nlinarith [hy.nonneg]

end DomainSeq

namespace ThirdPairData

open RetainedGaugedBound RetainedVariational DomainSeq

/-- **The transformation at the sites** (Core, `eq:third-base-site-bound`): there are `ρ > 0` and
`K ≥ 1`, depending on `G` and `L` only, with the following property.  Let `𝒟` be a sequence of
domains, in the Core the new sequence of the second operation, and `Λ` a set of sites whose blocks
lie in a set `Y`, at which the layers of `𝒟` have at most the indices of those of a second sequence
`𝒟'` for which the third configuration `c₁` is in the axial gauge.  Let `u` have its values in `G`
and take the gauge field `U_R`, with plaquettes of at most `ρ (a₀/a_j)²`, to the axial gauge of
`𝒟`, and let `R = e^{ia₀A''}U_R` on the bonds of `Y` with `a_j‖A''‖ ≤ τ ≤ ρ` on the blocks.  If
`u = s` on the determining set of `𝒟`, for a function `s` with values in `G` and with
`‖st - 1‖ ≤ δ ≤ ρ` on `Y`, then `‖(ut)^{±1} - 1‖ ≤ K (δ + τ)` on `Λ`. -/
theorem exists_anchorBound_mul_gauge (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → ∀ {e e' : ℕ} {he : e ≤ S.mT}
      {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R'] {𝒟 : DomainSeq S e he R}
      {𝒟' : DomainSeq S e' he' R'} {D : ThirdPairData N S} {Λ Y : Finset (Site S.size)}
      {F : GField G S.size} {s : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
      {u : Site S.size → G.carrier} {τ δ : ℝ},
      (∀ x ∈ Λ, 𝒟.blockSites (𝒟.blockPoint x) ⊆ Y) →
      (∀ x ∈ Λ, 𝒟.toDomSeq.sc x ≤ 𝒟'.toDomSeq.sc x) →
      (∀ x ∈ Λ, AxialOnBlock 𝒟'.toSeqDom (𝒟'.blockPoint x) (D.third.cast 𝒟'.size_eq_N0)) →
      F.toConfig = D.gaugeField →
      EqOnBondsIn Y D.config (expMul (S.spacing 0 : ℂ) D.form D.gaugeField) →
      (∀ y ∈ Y, s y ∈ G.carrier ∧ ‖((s y * D.gauge y : GLN) : Mat) - 1‖ ≤ δ) →
      (∀ x ∈ Λ, (u (bc 𝒟.toDomSeq x) : GLN) = s (bc 𝒟.toDomSeq x)) →
      (∀ x ∈ Λ, AxialOnBlock 𝒟.toSeqDom (𝒟.blockPoint x)
        ((F.gauge u).toConfig.cast 𝒟.size_eq_N0)) →
      (∀ x ∈ Λ, ∀ q ∈ plaquettesIn (𝒟.blockSites (𝒟.blockPoint x)),
        (plaqDev F q : ℝ) ≤ ρ * (S.spacing 0 / 𝒟.spacingAt x) ^ 2) →
      (∀ x ∈ Λ, ∀ b ∈ bondsIn (𝒟.blockSites (𝒟.blockPoint x)),
        𝒟.spacingAt x * ‖D.form b.1 b.2‖ ≤ τ) →
      0 ≤ τ → τ ≤ ρ → δ ≤ ρ →
      ∀ x ∈ Λ, AnchorBound ((u x : GLN) * D.gauge x) (K * (δ + τ)) := by
  obtain ⟨ρ, K, hρ, hK, key⟩ := exists_anchorBound_of_axialOnBlock_gauge G L
  refine ⟨min ρ (1 / 6), 2 * K, by positivity, by linarith, ?_⟩
  intro S hS e e' he he' R R' _ _ 𝒟 𝒟' D Λ Y F s u τ δ hY hsc hax hF hR hs hus hU hP hA hτ hτρ hδ
    x hx
  rw [le_min_iff] at hτρ hδ
  set p := 𝒟.blockPoint x with hp
  have hxp : x ∈ 𝒟.blockSites p := mem_blockSites_blockPoint x
  have hj : 𝒟.spacingAt x = S.spacing p.val.1 := congrArg S.spacing (sc_eq_of_mem_blockSites hxp)
  obtain ⟨hle, hsub⟩ := blockSites_subset_of_sc_le hxp (hsc x hx)
  have hyY := hY x hx (bc_mem_blockSites hxp)
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans (hs _ hyY).2
  have hst (y) (hy : y ∈ Y) : AnchorBound (s y * D.gauge y) (2 * δ) :=
    .of_norm_sub_one_le (hs y hy).2 (by linarith)
  -- the third configuration as a transform of that of the base
  set q : Site S.size → GLN := fun z ↦ ((u z : GLN) * D.gauge z)⁻¹ with hq
  have hthird : (D.config.gauge fun z ↦ (u z : GLN)).gauge q = D.third := by
    funext μ z
    simp only [config, Config.gauge, hq]
    group
  have hq' (z) (hz : z ∈ 𝒟.blockSites p) (X : Mat) : ‖Ad (q z) X‖ ≤ 2 * ‖X‖ := by
    have hzY := hY x hx hz
    have e₁ : q z = (s z * D.gauge z)⁻¹ * (s z * (u z : GLN)⁻¹) := by
      rw [hq]
      group
    have h₁ := ((hst z hzY).adBound_three_mul (by linarith)
      (Ad (s z * (u z : GLN)⁻¹) X)).2
    rw [e₁, Ad_mul]
    refine h₁.trans ?_
    rw [G.opNorm_Ad (mul_mem (hs z hzY).1 (inv_mem (u z).2))]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg X)
  have hy : AnchorBound (q (bc 𝒟.toDomSeq x)) (2 * δ) := by
    have := (hst _ hyY).inv
    rwa [← hus x hx] at this
  have := key hS 𝒟 p (F.gauge u) (AdF1 (fun z ↦ (u z : GLN)) D.form)
    (D.config.gauge fun z ↦ (u z : GLN)) q τ (2 * δ) hτ hτρ.1 (by linarith) (hU x hx)
    (fun q hq ↦ by
      rw [plaqDev_gauge, ← hj]
      exact (hP x hx q hq).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
    (fun b hb ↦ by
      rw [AdF1, G.opNorm_Ad (u b.2).2, ← hj]
      exact hA x hx b hb)
    (fun b hb ↦ by
      rw [GField.toConfig_gauge, hF, DirectAction.expMul_gauge']
      simp only [Config.gauge, hR b (bondsIn_mono (hY x hx) hb)])
    hq' (by
      rw [hthird]
      exact followsChains_one_iff.1 ((followsChains_one_iff.2 (hax x hx)).of_subset hle hsub))
    x hxp hy
  have h₂ := this.inv
  rw [hq, inv_inv] at h₂
  exact h₂.mono (by nlinarith)

end ThirdPairData

namespace Label

open RetainedGaugedBound DomainSeq

variable {G : GaugeGroup N} {C : CubeSystem} {n n' : ℕ} {ℓ : Label C n}

omit [NeZero N] in
/-- **The layers of the localised sequence of a label near a set `Λ`** (Core, the proof of
`prop:third-pair-base`, "The transformation at the sites"): if `Λ^∼ ⊂ Y₁` for the cubes of `π_{n'}`,
`n' ≤ n`, then at the sites of `Λ` the domains of the orders `m ≤ n'` of the sequence of the label
lie in those of the sequence localised to `Y₁`. -/
theorem le_sc_labelSeqOn (𝔟 : BoundaryParams C G) (hL : 11 ≤ C.L) {hn' : n' ≤ C.k} (hn : n' ≤ n)
    {Λ Y₁ : Finset (Site C.size)} (hΛ : (C.pi n' hn').enlargeSites 1 Λ ⊆ Y₁) {x : Site C.size}
    (hx : x ∈ Λ) {m : ℕ} (hm : m ≤ n') (hmx : m ≤ ℓ.toDomainSeq.toDomSeq.sc x) :
    m ≤ (ℓ.labelSeqOn 𝔟 Y₁).toDomSeq.sc x := by
  refine ((ℓ.labelSeqOn 𝔟 Y₁).toDomSeq.mem_iff x m).1 ((ℓ.labelSeqOn 𝔟 Y₁).mem_toDomSeq_Ω.2 ?_)
  rw [labelSeqOn, localisedSeq_Ω_of_le (hm.trans hn)]
  exact mem_inter.2 ⟨ℓ.toDomainSeq.mem_toDomSeq_Ω.1 ((ℓ.toDomainSeq.toDomSeq.mem_iff x m).2 hmx),
    CubeSystem.mem_minimalDomain_of_enlargeSites_subset hL 𝔟.M₁_le 𝔟.eMc_add_two_le hΛ hx
      (by simp) hm⟩

/-- **The transformation of the third pair at the sites** (Core, `prop:third-pair-base`,
`eq:third-base-site-bound`): there are `ρ > 0` and `K ≥ 1`, which depend on `G`, `L` and the radius
`r` of the logarithm only, with the following property. Let a second operation, with the label `ℓ'`
of the order `n' ≤ n`, have the domain `Y₃` with `Y₃^∼ ⊂ Y₁`, and let the layers of its new sequence
have at most the indices of those of the sequence of the first label at the sites of `Y₃`. Let `F =
U_R` be regular on `Y₃` in the units of the new sequence with the constant `ρ`, let `u^♭` be the
transformation to its axial gauge with the values `s` at the centres of the blocks, let the field
`A'₁` satisfy (b) with the constant `σ`, let the factors of the frame of `c₁` be as in the bound at
the centres, and let `c₁` be in the axial gauge of the sequence of the first label localised to
`Y₁`. Then `‖(u^♭t)^{±1} - 1‖ ≤ K (e + σ + (a + b + 2c))` on `Y₃`. -/
theorem IsThirdPairOperation.exists_anchorBound_axialGaugeAt_mul_gauge (G : GaugeGroup N)
    [CompactSpace G.carrier] (L : ℕ) {r : ℝ} (hr : 0 < r) : ∃ ρ K : ℝ, 0 < ρ ∧ 1 ≤ K ∧
    ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx}
      {𝔟 : BoundaryParams C G} {β β' t e eb α₀ : ℝ} {cr W₁ V : Config N C.size}
      {H₁ H₂ y₁ S₀ T₁ A H A₁ : Form1 N C.size} {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
      {w : Site C.size → G.carrier}
      {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
      {D : ThirdPairData N C.toScales} {n' : ℕ} {ℓ' : Label C n'} {P' : OperationParams}
      {𝒳' : Finset (Finset (C.pi n' ℓ'.ord_le).Idx)} {Y₃ : Finset (C.pi n' ℓ'.ord_le).Idx}
      {F : GField G C.size} {f υ g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
      {h₁ : Site C.size → G.carrier} {a b c σ : ℝ} {b' : Site C.size → ℝ}
      {s : Site C.size → G.carrier},
      ℓ.IsThirdPairOperation P 𝒳 Y 𝔟.hG 𝔟.eMc β β' t e eb α₀ cr W₁ V H₁ H₂ y₁ S₀ T₁ A H v w h₀ D →
      ∀ (h𝒳' : ℓ'.AreSmallOld P' 𝒳') (hL : 28 ≤ C.L), C.L = L → 𝔟.r = r → n' ≤ n →
      (C.pi n' ℓ'.ord_le).enlargeSites 1 ((C.pi n' ℓ'.ord_le).unionSites Y₃) ⊆
        (C.pi n ℓ.ord_le).unionSites Y →
      (∀ x ∈ (C.pi n' ℓ'.ord_le).unionSites Y₃,
        (h𝒳'.chainNewSeq hL).toDomSeq.sc x ≤ ℓ.toDomainSeq.toDomSeq.sc x) →
      -- the gauge field `U_R` and the transformation `u^♭`
      F.toConfig = D.gaugeField →
      IsUnitRegularOn C.toScales 𝔟.hG ((C.pi n' ℓ'.ord_le).unionSites Y₃)
        (h𝒳'.chainNewSeq hL).spacingAt ρ F.toConfig →
      (∀ y, (s y : GLN) = D.centreGauge (5 * C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)
        (fun z ↦ (h₁ z : GLN)) y) →
      -- the field `A'₁` of the frame `W₁`, and `T''`
      EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y \ ℓ.chainNbhd P.toOperationParams 𝒳 2) W₁
        (expMul (C.spacing 0 : ℂ) A₁ D.base) →
      (∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y \ ℓ.chainNbhd P.toOperationParams 𝒳 2),
        A₁ b.1 b.2 ∈ G.lieC ∧ C.spacing 0 * ‖A₁ b.1 b.2‖ < Real.log 2) →
      (∀ x ∈ (C.pi n' ℓ'.ord_le).unionSites Y₃,
        0 < b' x ∧ b' x ≤ (h𝒳'.chainNewSeq hL).spacingAt x) →
      (∀ x ∈ (C.pi n' ℓ'.ord_le).unionSites Y₃,
        x ∉ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
          ((9 * C.L ^ 𝔟.eMc - 2) * C.L ^ P.oldOrder n) →
        IsTwoUnitBoundAt C.toScales D.base A₁ ((h𝒳'.chainNewSeq hL).spacingAt x) (b' x) β x σ) →
      (∀ b ∈ bondsIn (ℓ.thirdSurface P 𝒳 Y),
        D.nearForm T₁ (5 * C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n) b.1 b.2 ∈ G.lieC) →
      -- the factors of the frame of `c₁`, and its axial gauge
      0 ≤ a → 0 ≤ b → 0 ≤ c →
      (∀ y ∈ (C.pi n ℓ.ord_le).unionSites Y, y ∉ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
          (5 * C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n) →
        D.frameGauge y = f y * h₁ y * υ y * (g y)⁻¹ ∧ ‖(f y : Mat) - 1‖ ≤ a ∧
          ‖(υ y : Mat) - 1‖ ≤ b ∧ ‖(g y : Mat) - 1‖ ≤ c) →
      (∀ p, AxialOnBlock (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites Y)).toSeqDom p
        (D.third.cast (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites Y)).size_eq_N0)) →
      0 ≤ σ → e ≤ ρ → σ ≤ ρ → a + b + 2 * c ≤ ρ →
      ∀ x ∈ (C.pi n' ℓ'.ord_le).unionSites Y₃,
        AnchorBound (((h𝒳'.chainNewSeq hL).axialGaugeAt (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG)
          𝔟.hr s F x : GLN) * D.gauge x) (K * (e + σ + (a + b + 2 * c))) := by
  obtain ⟨ρ₁, K₁, hρ₁, hK₁, key⟩ := ThirdPairData.exists_anchorBound_mul_gauge G L
  obtain ⟨K₂, hK₂, ρ₂, hρ₂, hbd⟩ := IsThirdPairInput.exists_isThirdPairBounded N
  obtain ⟨K₃, hK₃, ρ₃, hρ₃, hform⟩ := IsThirdPairOperation.exists_isTwoUnitBoundAt_gauge_max N
  set Q := 13 + 4 * K₂ + K₃ with hQ
  have hQ₀ : 0 < Q := by positivity
  set c₂ := if 0 < L then regAvgSmallConst G r L else 1 with hc₂
  have hc₂₀ : 0 < c₂ := by
    rw [hc₂]
    split_ifs with h
    exacts [regAvgSmallConst_pos G hr h, one_pos]
  refine ⟨min (min ρ₁ c₂) (min (min ρ₂ ρ₃) (min (ρ₁ / (2 * Q)) (1 / (1536 * Q)))), K₁ * Q,
    by positivity, one_le_mul_of_one_le_of_one_le hK₁ (by linarith), ?_⟩
  intro C n ℓ P 𝒳 Y 𝔟 β β' t e eb α₀ cr W₁ V H₁ H₂ y₁ S₀ T₁ A H A₁ v w h₀ D n' ℓ' P' 𝒳' Y₃ F f υ g
    h₁ a b c σ b' s h h𝒳' hL hCL hbr hn hY₃ hsc hF hreg hs hW hA hb' hσA hT ha hb hc hk hax hσ he
    hσρ habc x hx
  subst hCL hbr
  have he₀ := h.bound_nonneg
  have hs₀ : 0 ≤ a + b + 2 * c := by positivity
  set 𝒟 := h𝒳'.chainNewSeq hL with h𝒟
  set Λ := (C.pi n' ℓ'.ord_le).unionSites Y₃ with hΛ
  -- the smallness
  have hc₂' : c₂ = regAvgSmallConst G 𝔟.r C.L := ite_eq_left C.L_pos
  have hρQ {y : ℝ} (hy : y ≤ min (min ρ₁ c₂) (min (min ρ₂ ρ₃)
      (min (ρ₁ / (2 * Q)) (1 / (1536 * Q))))) : Q * y ≤ ρ₁ / 2 ∧ Q * y ≤ 1 / 1536 := by
    have h₁ := hy.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h₂ := hy.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    refine ⟨(mul_le_mul_of_nonneg_left h₁ hQ₀.le).trans_eq (by field_simp),
      (mul_le_mul_of_nonneg_left h₂ hQ₀.le).trans_eq (by field_simp)⟩
  obtain ⟨e₁, e₂⟩ := hρQ he
  obtain ⟨s₁, -⟩ := hρQ hσρ
  obtain ⟨u₁, u₂⟩ := hρQ habc
  have e₃ : 0 ≤ K₂ * e := by positivity
  have e₄ : 0 ≤ K₃ * e := by positivity
  have hQe : Q * e = 13 * e + 4 * (K₂ * e) + K₃ * e := by rw [hQ]; ring
  have hQσ : 13 * σ ≤ Q * σ := mul_le_mul_of_nonneg_right (by linarith) hσ
  have hQs : 13 * (a + b + 2 * c) ≤ Q * (a + b + 2 * c) :=
    mul_le_mul_of_nonneg_right (by linarith) hs₀
  have hB := hbd h.isThirdPairInput h.isGField_base 𝔟.hG (by omega) h.fourteen_le h.eMc_add_two_le
    h.areSmallOld h.isUnionOfComponents h.isThirdPairData h.isThirdPairNear h.isSecondBoxes
    h.exponent_nonneg h.exponent_le h.exponent_le_one h.base_nonneg h.spacing_div_mul_le
    (he.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  -- the blocks at the sites of `Λ`
  have hΛY : Λ ⊆ (C.pi n ℓ.ord_le).unionSites Y := (CubeGrid.subset_enlargeSites _ 1 _).trans hY₃
  have hj (y : Site C.size) : 𝒟.toDomSeq.sc y ≤ n' :=
    sc_le_of_notMem (by rw [h𝒟, AreSmallOld.chainNewSeq_Ω_succ]; exact notMem_empty _)
  have hblock (y : Site C.size) (hy : y ∈ Λ) : 𝒟.blockSites (𝒟.blockPoint y) ⊆ Λ := by
    have hj' :=
      (sc_eq_of_mem_blockSites (mem_blockSites_blockPoint (D := 𝒟) y)).symm.trans_le (hj y)
    intro z hz
    have hun := (CubeGrid.isUnion_unionSites (g := C.pi n' ℓ'.ord_le) Y₃).of_dvd
      ((C.cells_side_dvd_cells (hj'.trans ℓ'.ord_le) ℓ'.ord_le hj').trans
        (C.cells_side_dvd_pi ℓ'.ord_le))
    refine hun y hy (CubeGrid.mem_sites.2 ((CubeGrid.mem_sites.1 hz).trans
      (CubeGrid.mem_sites.1 (mem_blockSites_blockPoint (D := 𝒟) y)).symm))
  have hsp (y z : Site C.size) (hz : z ∈ 𝒟.blockSites (𝒟.blockPoint y)) :
      𝒟.spacingAt z = 𝒟.spacingAt y :=
    congrArg C.spacing ((sc_eq_of_mem_blockSites hz).trans
      (sc_eq_of_mem_blockSites (mem_blockSites_blockPoint (D := 𝒟) y)).symm)
  -- the units are at most those of the label, and those of the old sequence
  have hunit (y : Site C.size) (hy : y ∈ Λ) :
      𝒟.spacingAt y ≤ C.spacing (ℓ.toDomainSeq.toDomSeq.sc y) := C.spacing_monotone (hsc y hy)
  have hold (y : Site C.size) (hy : y ∈ Λ) :
      𝒟.spacingAt y ≤ (h.areSmallOld.chainOldSeq hL).spacingAt y := by
    refine (hunit y hy).trans (C.spacing_monotone ?_)
    exact ((h.areSmallOld.chainOldSeq hL).toDomSeq.mem_iff y _).1
      ((h.areSmallOld.chainOldSeq hL).mem_toDomSeq_Ω.2 (h.areSmallOld.Ω_subset_chainOldΩ _
        (ℓ.toDomainSeq.mem_toDomSeq_Ω.1 (ℓ.toDomainSeq.toDomSeq.mem_sc y))))
  have hgain : ℓ.unitGainOn P 𝒳 Y Λ 𝒟.spacingAt ≤ 1 :=
    unitGainOn_le_one (fun y _ ↦ (𝒟.spacingAt_pos y).le) hunit
  -- the plaquettes in the blocks
  have hplaq (y : Site C.size) (hy : y ∈ Λ) (q)
      (hq : q ∈ plaquettesIn (𝒟.blockSites (𝒟.blockPoint y))) :
      (plaqDev F q : ℝ) ≤ min ρ₁ c₂ * (C.spacing 0 / 𝒟.spacingAt y) ^ 2 := by
    obtain ⟨hlt, hsub⟩ := mem_plaquettesIn.1 hq
    have hcu : 𝒟.spacingAt y ≤ cornerUnit 𝒟.spacingAt q.1 q.2.1 q.2.2 :=
      le_cornerUnit_iff.2 fun z hz ↦ (hsp y z (hsub hz)).ge
    have p₀ := C.spacing_pos 0
    have p₁ := 𝒟.spacingAt_pos y
    rw [coe_plaqDev]
    refine (hreg.plaq_le _ _ _ hlt.ne (hsub.trans (hblock y hy))).trans ?_
    refine mul_le_mul (min_le_left _ _) (pow_le_pow_left₀ (div_nonneg p₀.le (p₁.le.trans hcu))
      (div_le_div_of_nonneg_left p₀.le p₁ hcu) 2) (sq_nonneg _) (by positivity)
  -- the bound of the field `A''`
  have hfield (y : Site C.size) (hy : y ∈ Λ) (b₀)
      (hb₀ : b₀ ∈ bondsIn (𝒟.blockSites (𝒟.blockPoint y))) :
      𝒟.spacingAt y * ‖D.form b₀.1 b₀.2‖ ≤ σ + K₃ * e := by
    have hz := (mem_bondsIn.1 hb₀).1
    have hzΛ := hblock y hy hz
    have hball (z) (hz : z ∈ Λ) (p) (hp : C.spacing 0 * dinf z p ≤ b' z + 2 * C.spacing 0) :
        p ∈ (C.pi n ℓ.ord_le).unionSites Y := by
      refine hY₃ ((C.pi n' ℓ'.ord_le).siteNbhd_subset_enlargeSites 1 Λ
        (mem_siteNbhd.2 ⟨z, hz, ?_⟩))
      have hz' : b' z ≤ C.L ^ n' * C.spacing 0 :=
        ((hb' z hz).2.trans (C.spacing_monotone (hj z))).trans_eq (C.spacing_eq_pow_mul n')
      have hd : (dinf z p : ℝ) ≤ ((C.L ^ n' + 2 : ℕ) : ℝ) := by
        refine le_of_mul_le_mul_left ?_ (C.spacing_pos 0)
        push_cast
        linarith
      have hd' : dinf z p ≤ C.L ^ n' + 2 := by exact_mod_cast hd
      have h₁ : 28 ^ 2 * C.L ^ 𝔟.eMc ≤ C.M := C.pow_eMc_le_M hL 𝔟.eMc_add_two_le
      have h₂ : 1 ≤ C.L ^ 𝔟.eMc := Nat.one_le_pow _ _ C.L_pos
      have h₃ : 1 ≤ C.L ^ n' := Nat.one_le_pow _ _ C.L_pos
      have h₄ : 3 * C.L ^ n' ≤ C.M * C.L ^ n' := Nat.mul_le_mul_right _ (by omega)
      rw [dinf_comm, C.pi_side, mul_one]
      omega
    have H := hform h hL (he.trans ((min_le_right _ _).trans ((min_le_left _ _).trans
      (min_le_right _ _)))) hW (fun b hb ↦ (hA b hb).2) hΛY hb' hold hball hσA (u := fun _ ↦ 1)
      (fun _ ↦ one_mem _) _ hzΛ
    have := (mul_norm_le_unitNorm (𝒟.spacingAt_pos _).le b₀.1).trans H.unitNorm_le
    rw [AdF1, G.opNorm_Ad (one_mem _), hsp y _ hz] at this
    refine this.trans (max_le (by linarith) (le_add_of_nonneg_of_le hσ ?_))
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK₃.le hgain) he₀
  have hsmem (y) : D.centreGauge (5 * C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)
      (fun z ↦ (h₁ z : GLN)) y ∈ G.carrier := hs y ▸ (s y).2
  have hax' (y) (hy : y ∈ Λ) : AxialOnBlock 𝒟.toSeqDom (𝒟.blockPoint y)
      ((F.gauge (𝒟.axialGaugeAt (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.hr s F)).toConfig.cast
        𝒟.size_eq_N0) := by
    refine axialOnBlock_of_chainStep (hr := 𝔟.hr) (hG := 𝔟.hG) hc₂₀.le hc₂'.le (fun q hq ↦ ?_)
      fun z _ m hm ↦ isAxialGauge_gauge_axialGaugeAt s F z m hm
    rw [plaqDev_gauge]
    have := hplaq y hy q hq
    rw [spacingAt, sc_eq_of_mem_blockSites (mem_blockSites_blockPoint (D := 𝒟) y)] at this
    exact this.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  refine (key rfl (𝒟 := 𝒟) (𝒟' := ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites Y)) (D := D) (Λ := Λ)
    (Y := (C.pi n ℓ.ord_le).unionSites Y) (F := F) (τ := σ + K₃ * e)
    (δ := 8 * e + 4 * (K₂ * e) + 5 * (a + b + 2 * c))
    (fun y hy ↦ (hblock y hy).trans hΛY)
    (fun y hy ↦ ℓ.le_sc_labelSeqOn 𝔟 (by omega) hn hY₃ hy (hj y) (hsc y hy))
    (fun y _ ↦ hax _) hF
    (fun b hb ↦ (h.eqOnBondsIn_config_and_form_mem hB (by omega) (by linarith) (by linarith) hW hA
      hT b hb).1)
    (fun y hy ↦ ⟨hsmem y, h.norm_centreGauge_mul_gauge_sub_one_le hB (by omega) (by linarith) e₃
      (by linarith) (fun z ↦ (h₁ z).2) ha hb hc (by linarith) hy (hk y hy)⟩)
    (fun y _ ↦ by rw [axialGaugeAt_apply_bc, hs]) hax'
    (fun y hy q hq ↦ (hplaq y hy q hq).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
    hfield (by positivity) (by linarith) (by linarith) x hx).mono ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rw [mul_add, mul_add]
  linarith

end Label

end CoreLean.WilsonLoop

end
