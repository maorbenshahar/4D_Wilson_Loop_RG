module

public import CoreLean.WilsonLoop.Core.AdmissibleParams
public import CoreLean.WilsonLoop.Core.BaseCurrent
public import CoreLean.WilsonLoop.Core.DeepMembership
public import CoreLean.WilsonLoop.Core.ThroughLayers

/-!
# First representatives in the sets of the constructions

Core `def:evaluation-pairs`(i), with the radii of `prop:chain-membership`.
`ConstructionNumbers` fixes the numbers once for the whole class. A `MinimiserRoot`
records the sequence, support, base and rows. Its admissibility is local in the reading
set only for the layer comparison, the collars and the weighted row bounds.
`ConstructionNumbers.minimisers` takes the simultaneous gauge orbit after imposing
the axial gauge. The separate trivial formation is `IsConstructionPair.trivial`.

The label is retained as a witness because the class is indexed by its domains alone,
whereas the definition of its support distinguishes order zero. The layer number
`sc` counts membership in the nested domains, including the top layer.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks RetainedVariational SequenceIndex SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- The fixed numbers of Core `def:evaluation-pairs`(i). The cascade envelope is
`StepNumbers.εbar` of `eq:cascade-factor`. The derived common upper bound involving
`C_r` is a consequence in `prop:membership-operation`, not an additional test on a root. -/
structure ConstructionNumbers (C : CubeSystem) (G : GaugeGroup N) [CompactSpace G.carrier] where
  /-- The block sizes, log radius and Lie input. -/
  boundary : BoundaryParams C G
  /-- The numbers of `thm:minimiser`. -/
  K : MinimiserConstants G boundary.r C.L
  /-- The boundary data use those numbers, with `M_c ≥ L R₂ M₁`. -/
  compatible : boundary.IsOfMinimiser K
  /-- The numbers of `thm:background-field`. -/
  Kd : BackgroundFieldNumbers
  /-- The radii of the sets. -/
  radii : EvaluationRadii
  /-- The exponents of the cascade. -/
  exponents : ThresholdData
  /-- The reference couplings and thresholds. -/
  steps : StepNumbers
  /-- The constant of `prop:history-regular`. -/
  Kb : ℝ
  /-- The constant of `lem:layer-representative`. -/
  Klr : ℝ
  /-- The threshold for regular averages. -/
  ϑf : ℝ
  /-- The number of `prop:relative-average-order`. -/
  C₃' : ℝ
  one_le : 1 ≤ C₃'
  Klr_pos : 0 < Klr
  ϑf_nonneg : 0 ≤ ϑf
  /-- Nonnegative plaquette envelope on the scales of the torus. -/
  envelope_nonneg : ∀ l ≤ C.k, 0 ≤ Kb * steps.εbar exponents C.L l

/-- The data behind a first representative of Core `def:evaluation-pairs`(i).
The separation is an index so the row space uses the given sequence itself. -/
structure MinimiserRoot (A : ConstructionNumbers C G) (R : ℕ) [NeZero R] where
  /-- The block size is `L^e`. -/
  e : ℕ
  he : e ≤ C.mT
  /-- “A sequence of domains”. -/
  D : DomainSeq C.toScales e he R
  /-- Its support in the sense of `def:support`. -/
  W : D.Support A.K.eM₁
    ((A.compatible.eM₁_le_eM.trans C.eM_le_mT).trans (Nat.le_add_right _ _)) A.K.R₂
  /-- The untransformed base gauge field. -/
  U : GField G C.size
  /-- The regularity constant of the averages. -/
  ε : ℝ
  /-- The bound parameter for the rows. -/
  εB : ℝ
  /-- The plaquette bounds. -/
  α : ℕ → ℝ
  /-- The weighted bounds. -/
  β : ℕ → ℝ
  /-- The function on positive layer bonds in `thm:background-field`. -/
  B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ

variable {A : ConstructionNumbers C G} {R : ℕ} [NeZero R] {n j : ℕ}
  {ℓ : Label C n} {X Y : Finset (Site C.size)}

namespace MinimiserRoot

/-- All tests on a minimiser in Core `def:evaluation-pairs`(i). Distances are in
fine lattice steps. The nontriviality test reads the field on its support, as in
`cor:through-layers`. -/
structure IsAdmissible (d : MinimiserRoot A R) (ℓ : Label C n) (j : ℕ)
    (X : Finset (Site C.size)) : Prop where
  /-- “A support which contains X”. -/
  support : X ⊆ d.W.sites
  /-- “At least the smaller of j and of the index of the layer of the label”. -/
  layers : ∀ x ∈ X, min j (ℓ.toDomainSeq.toDomSeq.sc x) ≤ d.D.toDomSeq.sc x
  /-- “A separation of at least 27”. -/
  separation : 27 ≤ R
  /-- “Of at least M_c if its base is the trivial gauge field”. -/
  block : A.boundary.eMc ≤ d.e
  /-- “A block size of at least M” for a nontrivial base. -/
  large : restrict d.W.sites d.U ≠ 1 → C.eM ≤ d.e
  /-- “Within the distance M a₁ of its domain Ω̂₁”. -/
  collar : restrict d.W.sites d.U ≠ 1 →
    siteNbhd (d.D.Ω 1) (C.M * C.L) ⊆ d.W.sites
  /-- “And of the part X° of X in the support of the label”. -/
  reading : restrict d.W.sites d.U ≠ 1 →
    siteNbhd (X ∩ ℓ.support) (C.M * C.L) ⊆ d.W.sites
  /-- “The points of the domain of the index l ... within the distance 20 M a_j of X°”. -/
  domains : restrict d.W.sites d.U ≠ 1 → ∀ l ≤ j,
    ℓ.Ω l ∩ siteNbhd (X ∩ ℓ.support) (20 * C.M * C.L ^ j) ⊆ d.D.Ω l
  /-- “At regular data” in the regular class of `thm:minimiser`. -/
  regular : restrict d.W.sites d.U ∈ regularFields d.D d.W.sites A.boundary.hG A.K.a₀v
  /-- “Its base is critical”. -/
  critical : IsStationary d.D d.W.sites A.boundary.hG (restrict d.W.sites d.U)
  /-- “And in its axial gauge”, before any simultaneous transform. -/
  axial : d.D.IsAxialGauge (TransportRule.mean C.toScales A.boundary.hr A.boundary.hG)
    A.boundary.hr d.U
  /-- “Averages which are regular”. -/
  averages : IsRegularData A.boundary.hr d.D d.W.sites (Data.averages A.boundary.hr d.U) d.ε
  /-- “With a constant ε̂ ≤ ϑ_f”. -/
  threshold : d.ε ∈ Set.Icc 0 A.ϑf
  /-- “Plaquettes in its domains Ω̂_l of at most α_l (a₀/a_l)²”. -/
  plaquettes : ∀ l ≤ C.k, ∀ p ∈ plaquettesIn (d.W.sites ∩ d.D.Ω l),
    (plaqDev d.U p : ℝ) ≤ d.α l * (C.spacing 0 / C.spacing l) ^ 2
  /-- “α₀ ≤ α₁ ≤ ...”. -/
  α_mono : MonotoneOn d.α (Set.Iic C.k)
  /-- “α_l ≤ K_b ε̄_l”. -/
  α_le : ∀ l ≤ C.k, d.α l ≤ A.Kb * A.steps.εbar A.exponents C.L l
  /-- “ε_B ≥ ε̂”. -/
  le_εB : d.ε ≤ d.εB
  /-- “C'_d ε_B ≤ a₁ᵛ”. -/
  small : A.Kd.Cd' * d.εB ≤ A.K.a₁v
  /-- “With values in 𝔤ᶜ” and “‖B(c)‖ ≤ C_d ε_B on every bond”. -/
  rows : d.B ∈ rowPolydiscC G _ (A.Kd.Cd * d.εB)
  /-- “At every point y ... whose block contains a site of X”, both the absolute
  and the scaled bound for every `i ≤ min {j, ĵ}` of `eq:layer-weighted-data`. -/
  weighted : d.D.LayerWeightedLE X A.Kd.δ₂ d.B j (1 / (2 * A.Klr)) d.β
  /-- “β₀ ≤ β₁ ≤ ...”. -/
  β_mono : MonotoneOn d.β (Set.Iic j)
  /-- “β_i ≤ 4 C'₃ ρ₁ᵢ”. -/
  β_le : ∀ i ≤ j, d.β i ≤ 4 * A.C₃' * A.radii.ρ₁ i

/-- The first representative `W₀` before taking its current (Core `eq:moved-minimiser`,
`def:evaluation-pairs`(i)). The axial minimiser also includes the gauge `w_B`. -/
def firstRepresentative (d : MinimiserRoot A R) : Config N C.size :=
  expMul (C.spacing 0) (d.D.backgroundForm A.boundary.hG d.W.sites
    (Data.averages A.boundary.hr d.U) d.U (A.Kd.Cd * d.εB) A.Kd.B₆ d.B) d.U.toConfig

variable {d : MinimiserRoot A R}

/-- The admissible rows are in the exact polydisc used by `cor:through-layers`. -/
theorem IsAdmissible.mem_layerPolydiscC (h : d.IsAdmissible ℓ j X) :
    d.B ∈ d.D.layerPolydiscC G X A.Kd.δ₂ j (1 / (2 * A.Klr)) d.β (A.Kd.Cd * d.εB) :=
  ⟨h.rows, h.weighted⟩

/-- The base is genuinely a base of `thm:background-field` under the minimiser
and background theorems on supports (Core `cor:through-layers`). -/
theorem IsAdmissible.isSupportBackgroundBase (h : d.IsAdmissible ℓ j X)
    (ho : A.K.IsMinimalOrbit A.boundary.hr A.boundary.hG)
    (hb : HasSupportMovedMinimiser A.K A.boundary.hr A.boundary.hG A.Kd) :
    d.D.IsSupportBackgroundBase A.boundary.hG d.W.sites A.K.a₀v
      (Data.averages A.boundary.hr d.U) d.U (A.Kd.Cd * d.εB) A.Kd.B₆ := by
  have hf := A.K.fits_of_le rfl A.boundary.heMc A.compatible.R₂_mul_M₁_le
    (NeZero.pos R) h.block d.D
  have H := ho.minimiserHyp hf d.W
  have he := h.threshold.1.trans h.le_εB
  have hV := h.averages.mono h.le_εB
  have ha := hV.mono (A.Kd.le_of_Cd'_mul_le he h.small)
  refine hb d.D hf _ d.W (A.compatible.L_mul_R₂_mul_M₁_le.trans
    (Nat.pow_le_pow_right C.L_pos h.block)) h.separation _ _ d.εB he h.small hV ?_ d.U rfl
  rw [DomainSeq.eq_axialMinimiser_averages H h.regular h.axial h.critical ha]
  exact H.isMinimal_axialMinimiser _ ha

/-- All local tests of `def:evaluation-pairs`(i) pass to smaller reading sets. -/
theorem IsAdmissible.restrict (h : d.IsAdmissible ℓ j X) (hYX : Y ⊆ X) :
    d.IsAdmissible ℓ j Y where
  support := hYX.trans h.support
  layers x hx := h.layers x (hYX hx)
  reading hu := (siteNbhd_mono (inter_subset_inter_right hYX) le_rfl).trans (h.reading hu)
  domains hu l hl := (inter_subset_inter_left (siteNbhd_mono
    (inter_subset_inter_right hYX) le_rfl)).trans (h.domains hu l hl)
  weighted x hx := h.weighted x (hYX hx)
  __ := h

end MinimiserRoot

/-- Simultaneous `G`-transforms of a configuration with its current and gauge field,
common to (i) and (ii) of Core `def:evaluation-pairs`. -/
def currentOrbit (hG : G.LieInput) (X : Finset (Site C.size)) (W : Config N C.size)
    (U : SupportField G X) : Set (PairOn N X × SupportField G X) :=
  {p | ∃ u : Site C.size → G.carrier,
    p = ((PairOn.ofCurrent (C.spacing 0) hG X W).gauge (fun x ↦ u x), U.gauge u)}

/-- The minimiser class of Core `def:evaluation-pairs`(i), including its simultaneous
transforms. The trivial formation is available separately for every label. -/
def ConstructionNumbers.minimisers (A : ConstructionNumbers C G)
    (Ω : ℕ → Finset (Site C.size)) (j : ℕ) (X : Finset (Site C.size)) :
    Set (PairOn N X × SupportField G X) :=
  {p | ∃ (n : ℕ) (ℓ : Label C n) (R : ℕ) (_ : NeZero R) (d : MinimiserRoot A R),
    ℓ.Ω = Ω ∧ d.IsAdmissible ℓ j X ∧
      p ∈ currentOrbit (C := C) A.boundary.hG X d.firstRepresentative (restrict X d.U)}

end CoreLean.WilsonLoop
