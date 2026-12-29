module

public import CoreLean.WilsonLoop.Core.LinkExtension
public import CoreLean.WilsonLoop.Core.MinimiserRestriction
public import CoreLean.WilsonLoop.Core.ThirdInsideBounds

/-!
# The third configuration inside a treated component (`prop:third-inside`)

Let `c_1` be the minimiser at complex data `𝖣_1 = e^{iB̂_1}𝖣_1^r` of the sequence of the label
localised to `Y_1`, formed about the minimiser `c_1^r` of the regular data `𝖣_1^r`.  Inside a
treated component, on `Y_h = W_h^{∼3}`, it is `(e^{ia₀𝓗'}c_1^r)^{w'}`: this is the restriction of a
minimiser at complex data to the sequence of the box (`Core/MinimiserRestriction.lean`).  The rows
`B_+` of its averages on the layers of the sequence of the box are those of `B̂_1` on the bonds
which are bonds of the same layer of the sequence of the label.  So `B_+ = 0` at the bonds with an
end in `W_h^{∼1}`, where both data are the field of the term, and `‖B_+‖ ≤ b°` on `𝐁₀`; the other
bonds lie next to the complement of `Y_h`.  This gives the first identity of `eq:third-inside` with
the first line of `eq:third-inside-bounds`.

## Main definitions

* `Label.IsInsideDatum`: the values of `B̂_1` in the component.

## Main statements

* `Label.boxHalfSeq_Ω_subset_labelSeqOn`: the domains of the sequence of the box lie in those of the
  sequence of the label localised to `Y_1`.
* `MinimiserConstants.IsMinimalOrbit.exists_thirdFamily`: the first identity of `eq:third-inside`,
  with its bounds and the holomorphy in the data.

## References

* Core: `prop:third-inside`, `eq:third-inside`, `eq:third-inside-bounds`, `def:chain-pair`(i), (v),
  `prop:comparison`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

open Finset _root_.CoreLean.GaugeGroup

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks LatticeKappa RetainedVariational SequenceIndex

local notation "GLN" => (Matrix (Fin _) (Fin _) ℂ)ˣ

/-! ### The two sequences -/

namespace Label

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}
  {Y₁ : Finset (Site C.size)}

/-- **The domains of the sequence of the box lie in those of the sequence of the label localised to
`Y₁`** (Core, `prop:third-inside`, the first fact), for `Y_h ⊆ Y₁`. -/
theorem boxHalfSeq_Ω_subset_labelSeqOn (hY : ℓ.oldNbhd X (P.oldOrder n) 3 ⊆ Y₁) (i : ℕ) :
    (ℓ.boxHalfSeq P X 𝔫).Ω i ⊆ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).Ω i := by
  rcases le_or_gt i (P.oldOrder n) with hi | hi
  · rw [boxHalfSeq, labelSeqOn, DomainSeq.localisedSeq_Ω_of_le hi,
      DomainSeq.localisedSeq_Ω_of_le (hi.trans (P.oldOrder_le n))]
    exact inter_subset_inter Subset.rfl (minimalDomain_mono hY i)
  · rw [boxHalfSeq, DomainSeq.localisedSeq_Ω_of_lt hi]
    exact empty_subset _

/-- A bond of the same layer of the sequence of the box and of the sequence of the label is one of
the sequence of the label localised to `Y₁` (Core, `prop:third-inside`, "The first identity"). -/
theorem mem_layerBonds_labelSeqOn (hY : ℓ.oldNbhd X (P.oldOrder n) 3 ⊆ Y₁) {j : ℕ} {hj : j ≤ C.k}
    {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds j hj)
    (hbD : b ∈ ℓ.toDomainSeq.layerBonds j hj) :
    b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds j hj := by
  have hsub := boxHalfSeq_Ω_subset_labelSeqOn (𝔫 := 𝔫) hY j
  have hD := (DomainSeq.mem_layerBonds _).1 hbD
  exact (DomainSeq.mem_layerBonds _).2 ⟨((DomainSeq.mem_layerBonds _).1 hb).1.imp (hsub ·) (hsub ·),
    fun h ↦ hD.2.1 (DomainSeq.localisedSeq_Ω_subset _ h),
    fun h ↦ hD.2.2 (DomainSeq.localisedSeq_Ω_subset _ h)⟩

/-- **The bonds of the layers with an end in `W_h^{∼1}`** (Core, the proof of `prop:third-inside`)
are bonds of the same layer of the old sequence: they are far from the complement of `Y_h`. -/
theorem IsSmallOld.mem_layerBonds_of_mem_bondsMeeting (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) {j : ℕ} {hj : j ≤ C.k} {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds j hj)
    (hbY : b ∈ C.bondsWithin j hj (ℓ.oldNbhd X (P.oldOrder n) 3))
    (hb₁ : b ∈ C.bondsMeeting j hj (ℓ.oldNbhd X (P.oldOrder n) 1)) :
    b ∈ ℓ.toDomainSeq.layerBonds j hj := by
  refine (DomainSeq.mem_layerBonds_or_mem_siteNbhd (D := ℓ.toDomainSeq) (by omega) 𝔫.M₁_le
    (disjoint_left.2 fun x hx ↦ hX.notMem_Ω_of_mem_oldNbhd_three hx) hb hbY).resolve_right
      fun hbS ↦ ?_
  have key (x) (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 1) (hxS : x ∈ siteNbhd
      (ℓ.oldNbhd X (P.oldOrder n) 3)ᶜ ((4 * C.L ^ 𝔫.cubeTest.eMc + 1) * C.L ^ P.oldOrder n)) :
      False := by
    obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hxS
    have h := hX.chainWidth_lt_dinf (oldNbhd_mono (by norm_num) hx) (mem_compl.1 hy)
    have hw := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hL 3)).trans
      (pow_three_mul_le_chainWidth (n := n) (P := P.toOperationParams) 𝔫.eMc_add_two_le)
    have hq : C.L ^ P.oldOrder n ≤ C.L ^ 𝔫.cubeTest.eMc * C.L ^ P.oldOrder n :=
      Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
    rw [add_mul, mul_assoc] at hxy
    omega
  have hbS' := Scales.mem_bondsWithin.1 (And.right hbS)
  exact (Scales.mem_bondsMeeting.1 hb₁).elim (key _ · hbS'.1) (key _ · hbS'.2)

variable (ℓ P X 𝔫 Y₁) in
/-- **The values of `B̂_1` in the component** (Core, the proof of `prop:third-inside`, "The first
identity"), for the rows `b` on the layers of the sequence of the label localised to `Y₁`:

* `b = 0` at the bonds with an end in `W_h^{∼1}`, where both sets of data are the field of the term;
* `‖b‖ ≤ b₀` at the bonds of the layer `h` in `Y_h` with no end in `W_h^{∼1}`, the bonds of `𝐁₀`
  over which the Core takes the supremum `b°`. -/
structure IsInsideDatum (b : LBond (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).toSeqDom →
    Matrix (Fin N) (Fin N) ℂ) (b₀ : ℝ) : Prop where
  eq_zero : ∀ j (hj : j ≤ C.k) (c : Fin 4 × Site (C.cellNum j))
    (hc : c ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds j hj),
    c ∈ C.bondsMeeting j hj (ℓ.oldNbhd X (P.oldOrder n) 1) →
      b ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).toLBond hj c hc) = 0
  norm_le : ∀ (hj : P.oldOrder n ≤ C.k) (c : Fin 4 × Site (C.cellNum (P.oldOrder n)))
    (hc : c ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds _ hj),
    c ∈ C.bondsWithin _ hj (ℓ.oldNbhd X (P.oldOrder n) 3) →
    c ∉ C.bondsMeeting _ hj (ℓ.oldNbhd X (P.oldOrder n) 1) →
      ‖b ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).toLBond hj c hc)‖ ≤ b₀

/-- **The rows of the averages have the bounds of the three sets of bonds** (Core, the proof of
`prop:third-inside`, "We determine `B_+`"): if the rows `B_+` of two configurations agree with the
rows `b` at the bonds of the same layer of both sequences, and `‖B_+‖ ≤ β`, then
`Label.IsInsideRow` holds for the norms of `B_+`. -/
theorem IsSmallOld.exists_isInsideRow (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (hY : ℓ.oldNbhd X (P.oldOrder n) 3 ⊆ Y₁) {U V : Config N C.size}
    {b : LBond (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).toSeqDom → Matrix (Fin N) (Fin N) ℂ}
    {β b₀ : ℝ} (hβ : ‖(ℓ.boxHalfSeq P X 𝔫).averageRows (ℓ.oldNbhd X (P.oldOrder n) 3) U V‖ ≤ β)
    (hb₀ : 0 ≤ b₀) (hb : ℓ.IsInsideDatum P X 𝔫 Y₁ b b₀)
    (heq : ∀ j (hj : j ≤ C.k) (c : Fin 4 × Site (C.cellNum j))
      (hc : c ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds j hj),
      c ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds j hj →
      c ∈ C.bondsWithin j hj (ℓ.oldNbhd X (P.oldOrder n) 3) →
        bondRows (C.complexAverages U j) (C.complexAverages V j) c =
          b ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).toLBond hj c hc)) :
    ∃ q, ℓ.IsInsideRow P X 𝔫 q β b₀ ∧ ∀ c, ‖(ℓ.boxHalfSeq P X 𝔫).averageRows
      (ℓ.oldNbhd X (P.oldOrder n) 3) U V c‖ ≤
        q c.scale (c.1.2.2, (ℓ.boxHalfSeq P X 𝔫).lbondSite c) := by
  classical
  set S := ℓ.boxHalfSeq P X 𝔫 with hS
  set ρ := S.averageRows (ℓ.oldNbhd X (P.oldOrder n) 3) U V with hρ
  refine ⟨fun j c ↦ if h : ∃ hj, c ∈ S.layerBonds j hj then ‖ρ (S.toLBond h.1 c h.2)‖ else 0,
    ⟨fun j hj c hc ↦ ?_, fun j hj c hc hne ↦ ?_, fun c hc hcY hc₁ ↦ ?_⟩, fun c ↦ ?_⟩
  · rw [dite_eq_left ⟨hj, hc⟩]
    exact (norm_le_pi_norm _ _).trans hβ
  · rw [dite_eq_left ⟨hj, hc⟩, norm_ne_zero_iff] at hne
    have hcY : c ∈ C.bondsWithin j hj (ℓ.oldNbhd X (P.oldOrder n) 3) := by
      by_contra h
      exact hne (DomainSeq.averageRows_toLBond_of_notMem hj hc h)
    refine ⟨hcY, fun hc₁ ↦ hne ?_⟩
    have hcD := mem_layerBonds_labelSeqOn (𝔫 := 𝔫) hY hc
      (hX.mem_layerBonds_of_mem_bondsMeeting hL hc hcY hc₁)
    rw [hρ, DomainSeq.averageRows_toLBond hj hc hcY, heq j hj c hcD hc hcY]
    exact hb.eq_zero j hj c hcD hc₁
  · split_ifs with h
    · have hcD := mem_layerBonds_labelSeqOn (𝔫 := 𝔫) hY h.2 hc
      rw [hρ, DomainSeq.averageRows_toLBond h.1 h.2 hcY, heq _ h.1 c hcD h.2 hcY]
      exact hb.norm_le h.1 c hcD hcY hc₁
    · exact hb₀
  · have h : ∃ hj, (c.1.2.2, S.lbondSite c) ∈ S.layerBonds c.scale hj :=
      ⟨c.2.1, S.mem_layerBonds_lbondSite c⟩
    change ‖ρ c‖ ≤ dite _ _ _
    rw [dite_eq_left h]
    exact (congrArg (fun c' ↦ ‖ρ c'‖) (S.layerBondEquiv.right_inv c)).ge

end Label

/-! ### The first identity -/

section Identity

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The first identity of `eq:third-inside`** (Core, `prop:third-inside`):
`c_1 = (e^{ia₀𝓗'}c_1^r)^{w'}` on the bonds of `Y_h = W_h^{∼3}`, with the first line of
`eq:third-inside-bounds`.  Where `thm:minimiser` holds at the numbers `K` and `prop:comparison` at
the numbers `Q`, there are for every bound `B₆` of the background field numbers `c > 0`, `K_h ≥ 0`
and `C ≥ 0`, and a bound of the exponent of the block size `M_c`, with the following property.

Let `X` be a small and old component of a label, `h` its order, and let `W₁` be a support of the
sequence of the label localised to a set `Y₁`, both containing `Y_h`.  Let `Z` be a regular centre
of this sequence on `W₁`: the regular data `𝖣_1^r`, regular with a constant `ε₁ ≤ c`, and their
minimal configuration `c_1^r` in the axial gauge (hypothesis (a)).  Let the averages of `c_1^r` on
the layers of the sequence of the box be regular on `Y_h` with a constant `ε'₁` (hypothesis (b)).
For the rows `b` with values in `𝔤^c` and `‖b‖ ≤ s ≤ c`, `s` at most the radius of the centre, let
`c_1(b)` be the minimiser at the data `e^{ib}𝖣_1^r`.  Then there are a form `𝓗'(b)` with values in
`𝔤^c` and a complex gauge transformation `w'(b)`, both holomorphic in `b`, for which the identity
holds on the bonds in `Y_h` (`IsFormMove`).  If `b = 0` at the bonds with an end in `W_h^{∼1}`, and
`‖b‖ ≤ b₀` on `𝐁₀` (`Label.IsInsideDatum`), they have on `Y_h^-` the bounds
`C λ_j (b₀ + e^{-δ₂ L M R_{h+1}/32} K_h‖b‖)` of the first line of `eq:third-inside-bounds`, with the
sentences after it (`Label.HasInsideBounds`); `δ₂` is the rate of `Q`.

`lem:local-reference`(i) is used at the numbers `c_R` and `C_R`, for the gauges of the units of
`c_1^r`.
The threshold `eMc₀` can be chosen before the centre bound `B₆`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_thirdFamily_uniform (hK : K.IsMinimalOrbit hr hG)
    {Q : ComparisonConstants} (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ eMc₀ : ℕ, ∀ ⦃B₆ : ℝ⦄, 0 ≤ B₆ → ∃ c Kh C : ℝ, 0 < c ∧ 0 ≤ Kh ∧ 0 ≤ C ∧
      ∀ ⦃T : CubeSystem⦄ ⦃n : ℕ⦄ ⦃ℓ : Label T n⦄ ⦃P : ROperationParams⦄
        ⦃X : Finset (T.pi n ℓ.ord_le).Idx⦄ ⦃𝔫 : StageNumbers T G⦄ ⦃eMc : ℕ⦄,
        eMc₀ ≤ eMc → 𝔫.MinimiserSetting K hr hG eMc → 28 ≤ T.L →
        ℓ.IsSmallOld P.toOperationParams X →
        ∀ ⦃cR CR : ℝ⦄, K.IsLocalReferenceConstants hG eMc cR CR →
        ∀ ⦃Y₁ : Finset (Site T.size)⦄, ℓ.oldNbhd X (P.oldOrder n) 3 ⊆ Y₁ →
        ∀ ⦃heM₁ : K.eM₁ ≤ T.mT + T.k⦄
          (W₁ : (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).Support K.eM₁ heM₁ K.R₂),
        ℓ.oldNbhd X (P.oldOrder n) 3 ⊆ W₁.sites →
        ∀ ⦃ε₁ ε' s : ℝ⦄, 0 ≤ ε₁ → ε₁ ≤ c → 0 ≤ s → s ≤ c → 0 ≤ ε' → ε' ≤ K.a₁v →
        K.B₃ * ε' ≤ cR → CR * (K.B₃ * ε') ≤ WalkLocal.retainedVectorSchauderGaugeCutoff N →
        ∀ ⦃Z : MinimiserCentre G T.toScales⦄, (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsRegularCentre
          𝔫.cubeTest.hr 𝔫.cubeTest.hG W₁.sites K.a₀v K.a₁v Z →
        IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) W₁.sites Z.data ε₁ →
        IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.oldNbhd X (P.oldOrder n) 3)
          (Data.averages 𝔫.cubeTest.hr Z.field) ε' →
        Z.bound = B₆ → s ≤ Z.radius →
        ∃ (H : (LBond (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).toSeqDom →
              Matrix (Fin N) (Fin N) ℂ) → Form1 N T.size)
          (w : (LBond (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).toSeqDom →
              Matrix (Fin N) (Fin N) ℂ) → Site T.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
          AnalyticOnNhd ℂ H (rowPolydiscC G _ s) ∧
          (∀ x, AnalyticOnNhd ℂ (fun b ↦ (w b x : Matrix (Fin N) (Fin N) ℂ))
            (rowPolydiscC G _ s)) ∧
          ∀ b ∈ rowPolydiscC G _ s,
            (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsComplexAxialMinimiserDefined 𝔫.cubeTest.hG
              W₁.sites K.a₀v Z.data Z.field Z.radius Z.bound
                (retainedBackgroundMovedData (Z.data.toLayer _) b) ∧
            IsFormMove G (ℓ.oldNbhd X (P.oldOrder n) 3) (T.spacing 0)
              ((SupportField.restrict W₁.sites Z.field).extend 1).toConfig (H b) (w b)
              ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).complexAxialMinimiser 𝔫.cubeTest.hG W₁.sites
                Z.data Z.field Z.radius Z.bound
                  (retainedBackgroundMovedData (Z.data.toLayer _) b)) ∧
            ∀ ⦃b₀ : ℝ⦄, 0 ≤ b₀ → ℓ.IsInsideDatum P X 𝔫 Y₁ b b₀ →
              ℓ.HasInsideBounds P.toOperationParams X
                ((SupportField.restrict W₁.sites Z.field).extend 1) (H b) (w b) Q.δ₂ C
                  (Kh * ‖b‖) b₀ := by
  have hB₆Q := Q.B₆_nonneg
  obtain ⟨ϱ, H⟩ := hK.exists_restrictionFamily_uniform hQ
  obtain ⟨eMc₀, heMc₀⟩ := exists_blockSize K.one_lt_L ϱ Q.δ₂_pos
  refine ⟨eMc₀, ?_⟩
  intro B₆ hB₆
  obtain ⟨c, Kh, hc, hKh, hrestr⟩ := H hB₆
  refine ⟨c, Kh, 2 * (L ^ 3 * (max 1 Q.Ctm * (8 * (2 * Q.B₆) *
    summationC1 L (1 / 2) (Q.δ₂ / 2)))), hc, hKh, ?_, ?_⟩
  · have := summationC1_nonneg L (1 / 2) (Q.δ₂ / 2)
    positivity
  intro T n ℓ P X 𝔫 eMc heMc hS hTL hX cR CR hR Y₁ hY heM₁ W₁ hW₁ ε₁ ε' s hε₁ hε₁c hs hsc hε' hε'a
    hcR hCR Z hZ hZε hZ' hbd hrad
  obtain rfl : T.L = L := hS.L_eq
  obtain rfl : 𝔫.cubeTest.r = r := hS.r_eq
  obtain rfl : 𝔫.cubeTest.eMc = eMc := hS.eMc_eq
  obtain ⟨hϱ, hr1, hlog⟩ := heMc₀ _ heMc
  have hmT : 2 ≤ T.mT := by have := T.eM_le_mT; have := 𝔫.eMc_add_two_le; omega
  set S := ℓ.boxHalfSeq P X 𝔫 with hSdef
  have hfit : K.Fits S := hS.fits le_rfl (by norm_num) S
  have hfit₁ : K.Fits (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) := hS.fits le_rfl (by norm_num) _
  have hmin := hK.minimiserHyp hfit (hS.boxHalfSupport hX)
  have hmin₁ := hK.minimiserHyp hfit₁ W₁
  have hΩ := Label.boxHalfSeq_Ω_subset_labelSeqOn (𝔫 := 𝔫) hY
  have hhk : P.oldOrder n ≤ T.k := hX.oldOrder_lt.le.trans ℓ.ord_le
  -- `c_1^r` is on `Y_h` the minimiser of the sequence of the box for its averages
  have hreal := hmin₁.toMinimiserUniquenessHyp.restrict_eq_axialMinimiser_averages
    hmin₁.hasCollar hmin.toMinimiserUniquenessHyp hmin.hasCollar hW₁ hΩ hZ.isRegularData
    hZ.restrict_field (hZ'.mono hε'a)
  obtain ⟨H, w, hH, hw, hmain⟩ := hrestr hmT hfit₁ hfit hϱ hΩ W₁ (hS.boxHalfSupport hX) hW₁
    hε₁ hε₁c hs hsc hZ hZε hbd hrad
  refine ⟨H, w, hH, hw, fun b hb ↦ ?_⟩
  obtain ⟨hdef, hrows, hcommon, hmove⟩ := hmain b hb
  refine ⟨hdef, hmove.toIsFormMove, fun b₀ hb₀ hdat ↦ ?_⟩
  obtain ⟨q, hq, hqb⟩ := hX.exists_isInsideRow hTL hY hrows.2 hb₀ hdat hcommon
  refine hX.hasInsideBounds hTL hmove.toHasComparisonBounds Q.δ₂_pos (by positivity) Q.Ctm_pos.le
    hr1 hlog (fun x hx ↦ ?_) hCR (by positivity) hb₀ hq hqb
  -- the gauges of the units
  have hsub : (ℓ.boxHalfSeq P X 𝔫).unitCube x ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 := fun z hz ↦ by
    refine Label.mem_oldNbhd_three_of_dinf_le hTL hx
      (((ℓ.boxHalfSeq P X 𝔫).mem_unitCube.1 hz).trans ?_)
    refine Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right T.L_pos ?_)
    exact (DomainSeq.sc_le_of_notMem (by simp [ℓ.boxHalfSeq_Ω_succ_oldOrder P X 𝔫])).trans
      (Nat.le_add_left _ _)
  have hgauge := hR.hasUnitGaugeOn_axialMinimiser rfl le_rfl le_rfl hS.R₂_mul_M₁_le hhk
    hX.isActive.one_le_oldOrder (ℓ.boxHalfSeq_Ω_succ_oldOrder P X 𝔫) (eM := T.eM)
    (by have := T.eM_le_mT; omega) 𝔫.eMc_add_two_le hmin.toMinimiserUniquenessHyp K.B₃_nonneg hε'
    hε'a hcR hZ' (TransportRule.mean T.toScales 𝔫.cubeTest.hr hG) fun z hz ↦
      Label.mem_oldNbhd_three_of_dinf_le hTL hx hz
  refine hgauge.congr fun c hc ↦ ?_
  have hcY := bondsIn_mono hsub hc
  have h := congrFun hreal ⟨c, hcY⟩
  exact congrArg Subtype.val ((SupportField.extend_of_mem 1 _ (bondsIn_mono hW₁ hcY)).trans
    (h.trans (SupportField.extend_of_mem 1 _ hcY).symm))

/-- The first identity of Core `prop:third-inside` for fixed `B₆`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_thirdFamily (hK : K.IsMinimalOrbit hr hG)
    {Q : ComparisonConstants} (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) {B₆ : ℝ} (hB₆ : 0 ≤ B₆) :
    ∃ (c Kh C : ℝ) (eMc₀ : ℕ), 0 < c ∧ 0 ≤ Kh ∧ 0 ≤ C ∧
      ∀ ⦃T : CubeSystem⦄ ⦃n : ℕ⦄ ⦃ℓ : Label T n⦄ ⦃P : ROperationParams⦄
        ⦃X : Finset (T.pi n ℓ.ord_le).Idx⦄ ⦃𝔫 : StageNumbers T G⦄ ⦃eMc : ℕ⦄,
        eMc₀ ≤ eMc → 𝔫.MinimiserSetting K hr hG eMc → 28 ≤ T.L →
        ℓ.IsSmallOld P.toOperationParams X →
        ∀ ⦃cR CR : ℝ⦄, K.IsLocalReferenceConstants hG eMc cR CR →
        ∀ ⦃Y₁ : Finset (Site T.size)⦄, ℓ.oldNbhd X (P.oldOrder n) 3 ⊆ Y₁ →
        ∀ ⦃heM₁ : K.eM₁ ≤ T.mT + T.k⦄
          (W₁ : (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).Support K.eM₁ heM₁ K.R₂),
        ℓ.oldNbhd X (P.oldOrder n) 3 ⊆ W₁.sites →
        ∀ ⦃ε₁ ε' s : ℝ⦄, 0 ≤ ε₁ → ε₁ ≤ c → 0 ≤ s → s ≤ c → 0 ≤ ε' → ε' ≤ K.a₁v →
        K.B₃ * ε' ≤ cR → CR * (K.B₃ * ε') ≤ WalkLocal.retainedVectorSchauderGaugeCutoff N →
        ∀ ⦃Z : MinimiserCentre G T.toScales⦄, (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsRegularCentre
          𝔫.cubeTest.hr 𝔫.cubeTest.hG W₁.sites K.a₀v K.a₁v Z →
        IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) W₁.sites Z.data ε₁ →
        IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.oldNbhd X (P.oldOrder n) 3)
          (Data.averages 𝔫.cubeTest.hr Z.field) ε' →
        Z.bound = B₆ → s ≤ Z.radius →
        ∃ (H : (LBond (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).toSeqDom →
              Matrix (Fin N) (Fin N) ℂ) → Form1 N T.size)
          (w : (LBond (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).toSeqDom →
              Matrix (Fin N) (Fin N) ℂ) → Site T.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
          AnalyticOnNhd ℂ H (rowPolydiscC G _ s) ∧
          (∀ x, AnalyticOnNhd ℂ (fun b ↦ (w b x : Matrix (Fin N) (Fin N) ℂ))
            (rowPolydiscC G _ s)) ∧
          ∀ b ∈ rowPolydiscC G _ s,
            (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsComplexAxialMinimiserDefined 𝔫.cubeTest.hG
              W₁.sites K.a₀v Z.data Z.field Z.radius Z.bound
                (retainedBackgroundMovedData (Z.data.toLayer _) b) ∧
            IsFormMove G (ℓ.oldNbhd X (P.oldOrder n) 3) (T.spacing 0)
              ((SupportField.restrict W₁.sites Z.field).extend 1).toConfig (H b) (w b)
              ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).complexAxialMinimiser 𝔫.cubeTest.hG W₁.sites
                Z.data Z.field Z.radius Z.bound
                  (retainedBackgroundMovedData (Z.data.toLayer _) b)) ∧
            ∀ ⦃b₀ : ℝ⦄, 0 ≤ b₀ → ℓ.IsInsideDatum P X 𝔫 Y₁ b b₀ →
              ℓ.HasInsideBounds P.toOperationParams X
                ((SupportField.restrict W₁.sites Z.field).extend 1) (H b) (w b) Q.δ₂ C
                  (Kh * ‖b‖) b₀ := by
  obtain ⟨eMc₀, h⟩ := hK.exists_thirdFamily_uniform hQ
  obtain ⟨c, Kh, C, H⟩ := h hB₆
  exact ⟨c, Kh, C, eMc₀, H⟩

end Identity

end WilsonLoop

end CoreLean
