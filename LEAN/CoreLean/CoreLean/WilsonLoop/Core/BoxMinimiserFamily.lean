module

public import CoreLean.WilsonLoop.Core.BoxChartData
public import CoreLean.WilsonLoop.Core.BoxWeightSplitting
public import CoreLean.WilsonLoop.Core.FreeMinimiserFamily
public import CoreLean.WilsonLoop.Core.MinimiserFamilyOnBonds

/-!
# The exponent of the box as a holomorphic function

Core `prop:box-denominator`, "The exponent": the increment
`F(B) = A(ζ_X, U_{n,X}(e^{iB} V^r_Λ)) - A(ζ_X, U^r_0)` of the weighted action, for `B` on the free
bonds `𝖡` of the box, is `Φ(B) - Φ_{1-ζ}(B)`, and both terms are holomorphic on the polydisc
`‖B‖_∞ ≤ r_⋆` of `𝔤^c`.

## Main definitions

* `CoreLean.WilsonLoop.Label.boxExponent`: `Φ - Φ_{1-ζ}` along a family of forms on `X`.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.mem_layerBonds_of_mem_boxFreeBonds`: the free bonds are
  bonds of the top layer of the minimal sequence of `X`.
* `CoreLean.WilsonLoop.Label.analyticOnNhd_boxExponent`: `F` is holomorphic along a family of the
  minimisers.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_boxMinimiser_family`: at a
  background with small plaquettes there is a family of the minimisers for which `F` is the
  increment of the weighted action at every real `B` in the polydisc.

## Implementation notes

The estimates of `DΦ` and of the fluctuation in the direction of one bond are
`DomainSeq.norm_fderiv_plaquetteActionOn_familyOn_single_le` and
`DomainSeq.derivativeBounds_familyOn_single`, which apply to the family of the last theorem.  Its
hypotheses on `K` are those of `MinimiserConstants.IsMinimalOrbit.exists_freeMinimiser_family`.

## References

* Core, `prop:box-denominator` ("The exponent"), `lem:data-action`(i)–(ii),
  `lem:support-moved-minimiser`, `eq:box-weight`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ} {C : CubeSystem}

namespace Label

variable {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {hG : G.LieInput}

omit [CompactSpace G.carrier] in
/-- **The free bonds are bonds of the top layer of the minimal sequence of `X`** (Core
`prop:box-denominator`, "The exponent"). -/
theorem IsSmallOld.mem_layerBonds_of_mem_boxFreeBonds (hX : ℓ.IsSmallOld P.toOperationParams X)
    (Q : CubeTestParams C G) (hMc : Q.eMc ≤ C.eM₂) (hM₁ : Q.M₁ ≤ C.L ^ Q.eMc)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ ℓ.boxFreeBonds P X R) :
    b ∈ (Q.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).layerBonds n ℓ.ord_le := by
  have h := Scales.mem_bondsWithin.1
    (hX.treatedBoxBonds_subset_bondsWithin_Ω Q hMc hM₁ (mem_boxFreeBonds.1 hb).1)
  rw [DomainSeq.mem_layerBonds, Q.freeSeq_Ω_succ]
  exact ⟨Or.inl h.1, notMem_empty _, notMem_empty _⟩

variable (ℓ X) in
/-- **`Φ - Φ_{1-ζ}`** (Core `prop:box-denominator`, "The exponent") at the form `H` on the fine
lattice: the increment from `U` to `e^{ia₀H} U` of the action on `X`, less that of the action with
the weight `1 - ζ_X`. -/
def boxExponent (U : Config N C.size) (H : Form1 N C.size) : ℂ :=
  let W := (C.pi n ℓ.ord_le).unionSites X
  (plaquetteActionOn W 1 (expMul (C.spacing 0) H U) - plaquetteActionOn W 1 U) -
    (plaquetteActionOn W (1 - ℓ.boxActionWeight X) (expMul (C.spacing 0) H U) -
      plaquetteActionOn W (1 - ℓ.boxActionWeight X) U)

omit [CompactSpace G.carrier] in
/-- **The exponent of the box is holomorphic along a holomorphic family of forms** (Core
`prop:box-denominator`, "The exponent"), in particular along a family of the minimisers
(`IsSupportedMinimiserFamily.analytic`). -/
theorem analyticOnNhd_boxExponent {e : ℕ} {he : e ≤ C.mT} {R₀ : ℕ} [NeZero R₀]
    {D : DomainSeq C.toScales e he R₀} {j : ℕ} {s : Finset (Fin 4 × Site (C.cellNum j))}
    {φ : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
    {r : ℝ} (h : AnalyticOnNhd ℂ φ (rowPolydiscC G (LBond D.toSeqDom) r)) (U : Config N C.size) :
    AnalyticOnNhd ℂ (fun A ↦ ℓ.boxExponent X U (D.familyOn hG j s φ A)) (Metric.closedBall 0 r) :=
  ((DomainSeq.analyticOnNhd_plaquetteActionOn_familyOn h _ _ _ U).sub analyticOnNhd_const).sub
    ((DomainSeq.analyticOnNhd_plaquetteActionOn_familyOn h _ _ _ U).sub analyticOnNhd_const)

end Label

variable [NeZero N] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The minimisers in the chart of the box, and its exponent** (Core `prop:box-denominator`, "The
exponent").  There are numbers, chosen before the torus, such that at a background `V^r_Λ` with
plaquettes at most `ε ≤ ε_s` on `X` there is a holomorphic family `φ` of the minimisers on `X`, with
the estimates of `lem:data-action`.  For every real `B` on the free bonds with `‖B‖_∞ ≤ r_s` the
minimiser of `e^{iB} V^r_Λ` is defined, its action is the action along the family, and the increment
of the weighted action is `Φ(B) - Φ_{1-ζ}(B)`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_boxMinimiser_family [ConnectedSpace G.carrier]
    {L m R₁ R₂ : ℕ} {ρ c C' a₀ a₁ B₃ β : ℝ} (hL : 28 ≤ L)
    {K : MinimiserConstants G r L} (hk : K.IsMinimalOrbit hr hG)
    (hbg : RetainedVariationalProblemOnSupportAt hG L m R₁ R₂ ρ c C' a₀ a₁ B₃ β)
    (hmK : m ≤ K.eM₁) (hR₂ : 4 * L ≤ R₂) (hR : R₂ ≤ K.R₂) (ha : K.a₀v ≤ a₀) (ha₁ : 0 < a₁)
    (hB₃ : 0 < B₃) :
    ∃ εs rs B₆ B₆' δ₂ CG ϱ : ℝ, 0 < εs ∧ 0 < rs ∧ 0 < B₆ ∧ 0 ≤ B₆' ∧ 0 < δ₂ ∧ 1 ≤ CG ∧
    ∀ eMc : ℕ, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ ((27 * L ^ eMc : ℕ) : ℝ) →
    ∀ (C : CubeSystem) (n : ℕ) (ℓ : Label C n) (P : ROperationParams)
      (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4)) (s : ℝ)
      (V : GField G (C.cellNum n)),
      𝔫.toHistoryTests.MinimiserSetting K hr hG eMc → ℓ.IsSmallOld P.toOperationParams X →
      𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V →
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ εs →
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε
        (ℓ.boxBackgroundAt P X 𝔫 R s V) →
    let Z := (C.pi n ℓ.ord_le).unionSites X
    let D := 𝔫.cubeTest.freeSeq n ℓ.ord_le Z
    let W := Site.cast D.size_eq_N0 '' (Z : Set (Site C.size))
    let V₀ := (cubeData C hr n ℓ.ord_le (ℓ.boxBackgroundAt P X 𝔫 R s V)).toLayer D
    let U := ((𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le Z
      (ℓ.boxBackgroundAt P X 𝔫 R s V)).extend 1).toConfig
    ∃ φ, IsDataAction (S := D.toSeqDom) hG W (U.cast D.size_eq_N0) V₀ a₀ (B₃ * ε) rs CG φ ∧
      IsSupportedMinimiserFamily D.toSeqDom hG W K.a₀v V₀ (U.cast D.size_eq_N0) rs B₆ B₆' δ₂ β φ ∧
      ∀ B : ↥(ℓ.boxFreeBonds P X R) → LieSpace hG, (∀ b, ‖LieSpace.val (B b)‖ ≤ rs) →
        𝔫.cubeTest.IsFreeDefined 𝔫.𝔱 n ℓ.ord_le Z (ℓ.boxChartField P X 𝔫 R s hG V B) ∧
        (𝔫.cubeTest.freeAction 𝔫.𝔱 n ℓ.ord_le Z (ℓ.boxChartField P X 𝔫 R s hG V B) : ℂ) =
          plaquetteActionOn Z 1 (expMul (C.spacing 0) (D.familyOn hG n (ℓ.boxFreeBonds P X R) φ
            fun b ↦ LieSpace.toLieC hG (B b)) U) ∧
        ((ℓ.boxWeightAction X 𝔫 (ℓ.boxChartField P X 𝔫 R s hG V B) -
            ℓ.boxWeightAction X 𝔫 (ℓ.boxBackgroundAt P X 𝔫 R s V) : ℝ) : ℂ) =
          ℓ.boxExponent X U (D.familyOn hG n (ℓ.boxFreeBonds P X R) φ
            fun b ↦ LieSpace.toLieC hG (B b)) := by
  obtain ⟨εs, rs, B₆, B₆', δ₂, CG, ϱ, hεs, hrs, hB₆, hB₆', hδ₂, hCG, H⟩ :=
    hk.exists_freeMinimiser_family hL hbg hmK hR₂ hR ha ha₁ hB₃
  refine ⟨εs, rs, B₆, B₆', δ₂, CG, ϱ, hεs, hrs, hB₆, hB₆', hδ₂, hCG, ?_⟩
  intro eMc hMc hϱ C n ℓ P X 𝔫 R s V hS hX hV ε hε hεs' hp Z D W V₀ U
  have key := H eMc hMc hϱ C hS.L_eq hS.eMc_le_mT hS.eMc_le_eM₂ 𝔫.𝔱 n ℓ.ord_le Z
    (CubeGrid.isUnion_unionSites X) (ℓ.boxBackgroundAt P X 𝔫 R s V) ε hε hεs' hp
  rw [← hS.cubeTest_eq] at key
  obtain ⟨φ, hda, hf, hreal⟩ := key
  refine ⟨φ, hda, hf, fun B hB ↦ ?_⟩
  have hbd (b) : ‖LieSpace.val (Function.extend Subtype.val B 0 b)‖ ≤ rs := by
    by_cases hb : b ∈ ℓ.boxFreeBonds P X R
    · rw [Function.extend_val_apply hb]
      exact hB _
    · simpa [Function.extend_val_apply' hb] using hrs.le
  obtain ⟨hd, u, -, hu⟩ := hreal (Function.extend Subtype.val B 0) (fun b hb ↦
    Label.extend_boxFreeBonds_eq_zero_of_notMem_bondsMeeting_Ω hS hX B hb) hbd
  rw [← Label.boxChartField_eq_expField hV] at hd hu
  rw [← DomainSeq.lieCRows_toLieC] at hu
  refine ⟨hd, ?_, Label.ofReal_boxWeightAction_sub ℓ X 𝔫 (u₀ := 1) (u := u) ?_ hu⟩
  · rw [CubeTestParams.freeAction, ofReal_action_eq_plaquetteActionOn]
    exact (plaquetteActionOn_eq_of_eqOnBondsIn_gauge hu).symm
  · rw [Config.gauge_one]

end CoreLean.WilsonLoop
