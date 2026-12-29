module

public import CoreLean.WilsonLoop.Core.CentredMinimiserMove
public import CoreLean.WilsonLoop.Core.CentredMinimiserReal

/-!
# The minimiser about a centre off its support, and for two centres

The minimiser `U^{ax}_W(𝖣)` about a centre (Core `def:chain-pair`(ii)) is a configuration of the
whole lattice.  Off the bonds of the support `W` it is the continuation of the minimal configuration
of the centre: the background field has the Dirichlet domain `W`, and the transformation of the
gauged move is trivial at the ends of these bonds.  So two minimisers on different supports which
are restrictions of one gauge field agree also on the bonds outside the supports, if the two centres
are continued in the same way.

At data with values in `G` the minimiser does not depend on the centre (the remark after
`def:chain-pair`: "it does not depend on `𝖣^r`"), and with the same continuations this holds on all
bonds.

## Main statements

* `DomainSeq.IsSupportBackgroundBase.complexAxialMinimiser_apply_of_notMem`,
  `DomainSeq.IsCentredMinimiserDefined.apply_of_notMem`: off the support the minimiser is the
  continuation of the centre.
* `DomainSeq.IsCentredMinimiserDefined.eqOnBondsIn`: two minimisers on different supports.
* `DomainSeq.IsCentredMinimiserDefined.eq_of_isRegularCentre`: two centres.

## References

* Core `def:chain-pair`(ii) and the remark after the definition, `thm:background-field`(ii),
  `def:gauged-move`, `prop:chain-domains`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open RetainedVariational SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  [NeZero R] {D : DomainSeq S e he R} {hG : G.LieInput} {W : Finset (Site S.size)} {a₀v : ℝ}

/-- **The background field vanishes off the bonds of the support** (Core,
`thm:background-field`(ii) with the Dirichlet domain `W`), at complex rows in the polydisc. -/
theorem IsSupportBackgroundBase.complexAxialForm_apply_of_notMem {V₀ : Data G S}
    {U₀ : GField G S.size} {ρ B₆ : ℝ} (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆)
    {V : LBond D.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hB : WilsonLoop.layerRows V (V₀.toLayer D) ∈ rowPolydiscC G (LBond D.toSeqDom) ρ)
    {b : Fin 4 × Site S.size} (hb : b ∉ bondsIn W) :
    D.complexAxialForm hG W V₀ U₀ ρ B₆ V b.1 b.2 = 0 := by
  have hA := (h.isLandauFamilyOn_supportBackgroundField.complex _ hB).piF1_eq
  rw [D.ef_preimage_toTorus] at hA
  rw [← Form1.cast_apply_cast D.size_eq_N0 (D.complexAxialForm hG W V₀ U₀ ρ B₆ V),
    cast_complexAxialForm, ← hA]
  exact Set.indicator_of_notMem (fun hx ↦ hb (mem_bondsOf_coe_iff.1
    ((SequenceOperators.cast_mem_bondsOf_image_cast _).1 hx))) (fun x ↦ _)

/-- **Off the bonds of the support the minimiser is the base** (Core, `def:chain-pair`(ii),
`def:gauged-move`): there the background field vanishes, and the transformation of the gauged move
is trivial at both ends of the bond, which lie off `Ω₁`. -/
theorem IsSupportBackgroundBase.complexAxialMinimiser_apply_of_notMem {V₀ : Data G S}
    {U₀ : GField G S.size} {ρ B₆ : ℝ} (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆)
    (hW : D.ContainsΩOneBonds W) {V : LBond D.toSeqDom → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hB : WilsonLoop.layerRows V (V₀.toLayer D) ∈ rowPolydiscC G (LBond D.toSeqDom) ρ)
    {b : Fin 4 × Site S.size} (hb : b ∉ bondsIn W) :
    D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ V b.1 b.2 = U₀ b.1 b.2 := by
  rw [complexAxialMinimiser, gaugedMove_eq_gauge, Config.gauge,
    moveGauge_eq_one_of_notMem_Ω_one fun hx ↦ hb (hW b (.inl hx)),
    moveGauge_eq_one_of_notMem_Ω_one fun hx ↦ hb (hW b (.inr hx)), one_mul, inv_one, mul_one]
  simp only [AverageHolo.moveC, Pi.smul_apply, h.complexAxialForm_apply_of_notMem hB hb, smul_zero,
    expU_zero, one_mul, GField.toConfig_apply]

namespace IsCentredMinimiserDefined

variable {Z Z' : MinimiserCentre G S} {V V' : ComplexData N S}

/-- **Off the bonds of the support the minimiser about a centre is the continuation of its minimal
configuration** (Core, `def:chain-pair`(ii)). -/
theorem apply_of_notMem (h : D.IsCentredMinimiserDefined hG W a₀v Z V)
    (hW : D.ContainsΩOneBonds W) {b : Fin 4 × Site S.size} (hb : b ∉ bondsIn W) :
    D.centredMinimiser hG W Z V b.1 b.2 = Z.field b.1 b.2 :=
  h.isSupportBackgroundBase.complexAxialMinimiser_apply_of_notMem hW h.layerRows_mem hb

/-- **A minimiser which is the restriction of a gauge field is this field on all bonds**, if the
centre is continued by the field. -/
theorem eq_toConfig (h : D.IsCentredMinimiserDefined hG W a₀v Z V) (hW : D.ContainsΩOneBonds W)
    {F : GField G S.size} (hF : EqOnBondsIn W (D.centredMinimiser hG W Z V) F.toConfig)
    (hZ : ∀ b ∉ bondsIn W, Z.field b.1 b.2 = F b.1 b.2) :
    D.centredMinimiser hG W Z V = F.toConfig := by
  funext μ x
  by_cases hb : (μ, x) ∈ bondsIn W
  · exact hF (μ, x) hb
  · exact (h.apply_of_notMem hW hb).trans (congrArg Subtype.val (hZ (μ, x) hb))

/-- **Two minimisers on the supports `Y ∩ T` and `Y' ∩ T`, `Y ⊆ Y'`, agree on all bonds of `Y`** if
they are restrictions of one configuration to their supports (Core, `prop:chain-domains`), and the
minimal configurations of the two centres are continued in the same way off `T`. -/
theorem eqOnBondsIn {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} [NeZero R'] {D' : DomainSeq S e' he' R'}
    {Y Y' T : Finset (Site S.size)} {a₀v' : ℝ}
    (h : D.IsCentredMinimiserDefined hG (Y ∩ T) a₀v Z V)
    (h' : D'.IsCentredMinimiserDefined hG (Y' ∩ T) a₀v' Z' V')
    (hW : D.ContainsΩOneBonds (Y ∩ T)) (hW' : D'.ContainsΩOneBonds (Y' ∩ T)) (hY : Y ⊆ Y')
    {c : Config N S.size} (hc : EqOnBondsIn (Y ∩ T) (D.centredMinimiser hG (Y ∩ T) Z V) c)
    (hc' : EqOnBondsIn (Y' ∩ T) (D'.centredMinimiser hG (Y' ∩ T) Z' V') c)
    (hZ : ∀ b ∈ bondsIn Y, b ∉ bondsIn T → Z.field b.1 b.2 = Z'.field b.1 b.2) :
    EqOnBondsIn Y (D.centredMinimiser hG (Y ∩ T) Z V) (D'.centredMinimiser hG (Y' ∩ T) Z' V') :=
  fun b hb ↦ by
    by_cases hT : b ∈ bondsIn T
    · have hin {Y₀ : Finset (Site S.size)} (h₀ : b ∈ bondsIn Y₀) : b ∈ bondsIn (Y₀ ∩ T) :=
        mem_bondsIn.2 ⟨mem_inter.2 ⟨(mem_bondsIn.1 h₀).1, (mem_bondsIn.1 hT).1⟩,
          mem_inter.2 ⟨(mem_bondsIn.1 h₀).2, (mem_bondsIn.1 hT).2⟩⟩
      exact (hc b (hin hb)).trans (hc' b (hin (bondsIn_mono hY hb))).symm
    · rw [h.apply_of_notMem hW fun h₀ ↦ hT (bondsIn_mono inter_subset_right h₀),
        h'.apply_of_notMem hW' fun h₀ ↦ hT (bondsIn_mono inter_subset_right h₀), hZ b hb hT]

/-- **At data with values in `G` the minimiser does not depend on the centre** (Core, the remark
after `def:chain-pair`: "it does not depend on `𝖣^r`"), on all bonds, for two regular centres which
are continued in the same way off the support: on the support both are the minimal configuration for
the data which is in the axial gauge. -/
theorem eq_of_isRegularCentre [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {a₁v B₃ : ℝ}
    (h : D.IsCentredMinimiserDefined hG W a₀v Z V) (h' : D.IsCentredMinimiserDefined hG W a₀v Z' V)
    (hZ : D.IsRegularCentre hr hG W a₀v a₁v Z) (hZ' : D.IsRegularCentre hr hG W a₀v a₁v Z')
    (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) (hW : D.HasCollar W) {V₀ : Data G S}
    (hV : ∀ i hi, ∀ b ∈ D.layerBonds i hi, b ∈ S.bondsWithin i hi W →
      V i b.1 b.2 = V₀ i b.1 b.2)
    (hV₀ : IsRegularData hr D W V₀ a₁v)
    (hoff : ∀ b ∉ bondsIn W, Z.field b.1 b.2 = Z'.field b.1 b.2) :
    D.centredMinimiser hG W Z V = D.centredMinimiser hG W Z' V := by
  obtain ⟨c, hc, hcW⟩ := hZ.exists_centredMinimiser_eq H hW hV hV₀ h
  obtain ⟨c', hc', hcW'⟩ := hZ'.exists_centredMinimiser_eq H hW hV hV₀ h'
  funext μ x
  by_cases hb : (μ, x) ∈ bondsIn W
  · rw [hc, hc']
    exact congrArg Subtype.val (congrFun (hcW.trans hcW'.symm) ⟨(μ, x), hb⟩)
  · rw [h.apply_of_notMem hW.containsΩOneBonds (b := (μ, x)) hb,
      h'.apply_of_notMem hW.containsΩOneBonds (b := (μ, x)) hb, hoff (μ, x) hb]

end IsCentredMinimiserDefined

end CoreLean.WilsonLoop.DomainSeq
