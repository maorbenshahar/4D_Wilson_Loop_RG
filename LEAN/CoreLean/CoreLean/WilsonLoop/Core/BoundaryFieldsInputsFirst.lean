module

public import CoreLean.WilsonLoop.Core.BoundaryFieldsAtPairFirst
public import CoreLean.WilsonLoop.Core.MembershipMoves

/-!
# The first field near the boundary, at the pairs of the constructions

`MinimiserConstants.SuppliesFirstBoundary` is the first conclusion of `prop:boundary-fields` (Core)
for a regular argument.  Here its hypotheses are derived from the data of
`prop:membership-moves`: a pair with the explicit conditions of `𝔈_n(Y; θρ)` over the gauge field of
the base, the regularity `eq:argument-regular` of this field on `Y`, and a factor field as the field
of the move.  The families must have the admissibility `ArgumentNumbers.Supplies` of
`lem:argument-admissible`(ii), which stays a hypothesis.

## Main statements

* `IsLayerPairRep.isBoxArgument`: the hypotheses of `prop:first-configuration` on the boxes hold at
  the pair with `ε ≥ 2ρ_{0,n} + 2C'₃ρ_{1,n}`, in every component in `Y`.
* `MinimiserConstants.SuppliesFirstBoundary.of_explicitConditions`: the first field is defined at
  the pair and has `eq:boundary-field-condition`, and the sources of the first link are at most
  `2ρ_{0,n}`.

## References

* Core `prop:boundary-fields`, `prop:membership-moves`, `lem:boundary-field-first`,
  `lem:argument-admissible`, `prop:regular-averages`(ii), `lem:factor-field`(ii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks Transports
open scoped Label

variable {L N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The hypotheses on the boxes at a pair of the constructions** (Core, the proof of
`prop:membership-moves`: "in a component of `𝒳` the plaquettes of `U` are at most
`ρ_{0,n}(a_0/a_n)²`, those of `M^n(U)` are at most `2ρ_{0,n}`, and `a_n‖A'‖_∞ ≤ ρ_{1,n}`"): for a
pair on `Y` over `U₀` with the explicit conditions of `𝔈_n(Y; θρ)` for the new sequence, they hold
in every component in `Y` with every `ε ≥ 2ρ_{0,n} + 2C'₃ρ_{1,n}`. -/
theorem IsLayerPairRep.isBoxArgument {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
    {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {Y : Finset (C.pi n ℓ.ord_le).Idx}
    {Ps : PairSpaceParams N C G} {Rρ : EvaluationRadii}
    {q : PairOn N ((C.pi n ℓ.ord_le).unionSites Y)} {U₀ : GField G C.size} {A' : Form1 N C.size}
    {F : SecondEntryForms N C.size}
    (h : IsLayerPairRep C G Ps.βd Ps.Br (h𝒳.chainNewSeq hL).Ω n (Rρ.scaledBounds Ps.β n) q
      (SupportField.restrict _ U₀) A' F) (hr : G.IsLogRadius r)
    (hρ₀ : Rρ.ρ₀ n ≤ regAvgUniformConst G r) {C₃ ε : ℝ} (hC₃ : 0 ≤ C₃)
    (hε : 2 * Rρ.ρ₀ n + 2 * C₃ * Rρ.ρ₁ n ≤ ε)
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {c₉ B₈ ρ B₆ : ℝ}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    (hz : ∀ X ∈ 𝒳, X ⊆ Y → z X = ℓ.boxPairCentreAt P X 𝔫 (R X) c₉ B₈ ρ B₆ ε
      (fieldAverage C.toScales hr n ℓ.ord_le U₀)) :
    ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃ ε Y U₀ A' z := by
  have hlayer {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hXY : X ⊆ Y) {x : Site C.size}
      (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) :
      x ∈ layerOf (h𝒳.chainNewSeq hL).Ω n ((C.pi n ℓ.ord_le).unionSites Y) n := by
    rw [layerOf_self]
    exact mem_inter.2 ⟨CubeGrid.unionSites_mono hXY hx, h𝒳.unionSites_subset_chainNewSeq_Ω hL hX hx⟩
  obtain ⟨h₁, -, h₃⟩ := Rρ.scaledBounds_le_radii Ps.β_pos.le Ps.β_lt_one.le n n
  have h₀ := (Rρ.ρ₀_pos n).le
  have h₂ := (Rρ.ρ₁_pos n).le
  refine ⟨fun X hX hXY p hp ↦ ?_, fun X hX hXY b hb ↦ ?_, hz⟩
  · have hsub := CubeGrid.unionSites_mono (g := C.pi n ℓ.ord_le) hXY
    refine (plaqDev_fieldAverage_le_two_mul_of_le_uniform C.toScales hr ℓ.ord_le
      ((CubeGrid.isUnion_unionSites X).of_dvd (C.cells_side_dvd_pi ℓ.ord_le)) le_rfl h₀ hρ₀
      (fun x μ κ hx ↦ ?_) le_rfl p ?_).trans ((le_add_of_nonneg_right (by positivity)).trans hε)
    · have hx' := hx (mem_plaqCorners_self ..)
      by_cases hμ : μ = κ
      · subst hμ
        have h1 : plaq U₀.toConfig μ μ x = 1 := by rw [plaq_eq]; group
        rw [coe_plaqDev, h1, Units.val_one, sub_self, SupportCont.hs_zero]
        exact mul_nonneg h₀ (sq_nonneg _)
      · have h' := h.plaq_le n le_rfl x μ κ hμ (hx.trans hsub) (hlayer hX hXY hx')
        have hU := (SupportField.eqOnBondsIn_toConfig_extend_restrict _ U₀ 1).mono (hx.trans hsub)
        rw [plaqDev_congr (p := (x, μ, κ)) hU] at h'
        exact h'.trans (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _))
    · have hp' := plaqCorners_subset_iff.1 (mem_plaquettesIn.1 hp).2
      simp only [CubeGrid.mem_pointsIn] at hp'
      simp only [DomainSeq.plaqCornerSites, insert_subset_iff, singleton_subset_iff]
      exact hp'
  · have hA' := (h.form_le n le_rfl b (bondsIn_mono (CubeGrid.unionSites_mono hXY) hb)
      (hlayer hX hXY (mem_bondsIn.1 hb).1)).trans h₁
    have := mul_le_mul_of_nonneg_left hA' (show 0 ≤ 2 * C₃ by positivity)
    linarith

variable {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {c₉ B₈ : ℝ}

/-- **The first field near the boundary, at a pair of the constructions** (Core,
`prop:boundary-fields`, "The first field" and "The number `ς_3`").  Let `q` be a pair on `Y` over
the gauge field `U` of the base with the explicit conditions of `𝔈_n(Y; θρ)` for the new sequence,
where `ρ_{1,i} ≤ C_ρρ_{0,i}`, and let `U` satisfy `eq:argument-regular` on `Y` with the constant
`t`.  Let `ε ≥ 2ρ_{0,n} + 2C'₃ρ_{1,n}`, and let the boxes have the centres at `M^n(U)` and `ε`.  In
the frame `(𝐔, K, ψ, p)` of the pair the field `𝐇₃` is defined for all parameters which live on the
cubes of `Y⁻`, its constraint field is small, and it satisfies `eq:boundary-field-condition` near
the boundary of `Y₃`.  If the field `𝔄` of the move is a factor field (`lem:factor-field`(ii)) with
a coefficient `σ ≤ 1`, the sources of the first link are at most `2ρ_{0,n}`.

The numerical conditions are those of `BoundaryScale`, which `BoundaryFieldNumbers.hasScales` gives
from `eq:boundary-constants` and `eq:boundary-smallness`.  The hypothesis
`ArgumentNumbers.Supplies` is `lem:argument-admissible`(ii). -/
theorem MinimiserConstants.SuppliesFirstBoundary.of_explicitConditions
    {W : LocalisationWalkConstants L} {c C₃ C₃₆ : ℝ}
    (H : K.SuppliesFirstBoundary hr hG eMc c₉ B₈ W c C₃ C₃₆) (hC₃ : 0 ≤ C₃)
    {B : BoundaryFieldNumbers} (hB₈ : (B.B₈ : ℝ) = B₈) (hB₃ : (B.C₃ : ℝ) = C₃)
    (hB₃₆ : (B.C₃₆ : ℝ) = C₃₆) {C : CubeSystem} {𝔫 : StageNumbers C G}
    (h𝔫 : 𝔫.UsesMinimiserConstants K hr hG eMc) (heMc : eMc ≤ C.eM₂) {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {Y₃ Y : Finset (C.pi n ℓ.ord_le).Idx}
    (hY₃ : Cubes.IsUnionOfComponents 𝒳 Y₃) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
    (hsub : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₃) ⊆
      (C.pi n ℓ.ord_le).unionSites Y)
    (S : BoundaryScale B W C.M n) (hd : S.d ≤ c) (hε : 0 < S.ε) (h16 : (C.M : ℝ) ^ 16 * S.ε ≤ c)
    (h5 : (C.M : ℝ) ^ 5 * C.R n * S.ε ≤ c) {hw : W.w ≤ C.eM}
    {E : ParameterFamilies newWalkSeq[h𝒳, hL, hw].toSeqDom hG C.eM n S.κ}
    (hE : W.IsSupplied (W.c₁₂ * Real.exp (-(112 * S.κ))) E) (hA : S.A.Supplies hG C.L)
    (hwalk : S.A.IsWalkFor (h𝒳.chainNewSeq hL) n (200 * L) W.w)
    {ν : FlowNumbers} (hβ : 1 / 2 ≤ ν.βd) (hβ' : ν.βd < 1) (hδ : 0 ≤ ν.rate)
    {Ps : PairSpaceParams N C G} (hPs : Ps.βd = ν.βd) {Rρ : EvaluationRadii}
    (hS : ∀ i ≤ n, S.ρ i = Rρ.ρ₀ i) (hmono : ∀ i ≤ n, Rρ.ρ₀ i ≤ Rρ.ρ₀ n)
    (hρ₁ : ∀ i ≤ n, Rρ.ρ₁ i ≤ S.Cρ * Rρ.ρ₀ i) (hρ₀ : Rρ.ρ₀ n ≤ regAvgUniformConst G r)
    (hbox : 2 * Rρ.ρ₀ n + 2 * C₃ * Rρ.ρ₁ n ≤ S.ε) {Z : ℓ.ChainCentre G}
    {q : PairOn N ((C.pi n ℓ.ord_le).unionSites Y)} {A' : Form1 N C.size}
    {F : SecondEntryForms N C.size}
    (hq : IsLayerPairRep C G Ps.βd Ps.Br (h𝒳.chainNewSeq hL).Ω n (Rρ.scaledBounds Ps.β n) q
      (SupportField.restrict _ Z.base) A' F)
    (hU : SupportField.restrict _ Z.base ∈
      regularFields (h𝒳.chainNewSeq hL) ((C.pi n ℓ.ord_le).unionSites Y) hG S.t)
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {ρ B₆ : ℝ}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    (hz : ∀ X ∈ 𝒳, X ⊆ Y → z X = ℓ.boxPairCentreAt P X 𝔫 (R X) c₉ B₈ ρ B₆ S.ε
      (fieldAverage C.toScales hr n ℓ.ord_le Z.base))
    {p : ℕ} (hp : 6 ≤ p) (hp' : p ≤ 8) (hpR : p = 6 → ∀ X ∈ 𝒳, X ⊆ Y → R X = 1)
    {s₃ : (C.pi n ℓ.ord_le).Idx → ℂ}
    (hs : CubeSystem.IsCubeParameters S.κ (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y)
      (Cubes.shrink 1 Y) s₃) {Φ : PairFrame N C.size}
    (hΦ : Φ = q.frame (C.spacing 0) F ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y)))
    {H₃ : Form1 N C.size}
    (hH₃ : H₃ = h𝒳.firstField hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z Y s₃ E Φ) :
    newWalkSeq[h𝒳, hL, hw].IsCubeFieldDefined E (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y)
      s₃ Φ (Cubes.shrink 1 Y) ∧
    newWalkSeq[h𝒳, hL, hw].IsSmallCubeData E (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y)
      s₃ Φ 1 (h𝒳.firstFieldRows hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z hw Φ.pairConfig) ∧
    (∀ μ x, H₃ μ x ∈ G.lieC) ∧
    (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).IsBoundarySmall
      E.β Z.base.toConfig H₃ ((C.pi n ℓ.ord_le).unionSites Y₃)
        (7 * (C.L ^ eMc * C.L ^ n)) n S.b S.ρ ∧
    ∀ {ι : Type*} {a : ι → Form1 N C.size} {l : List ι} {σ : ℝ} {𝔄 : Form1 N C.size}, σ ≤ 1 →
      IsFactorField G ((SupportField.restrict (h𝒳.firstSetting 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites Y₃)).X Z.base).extend 1).toConfig
          (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).X a l n
            (fun i ↦ σ * (1 / 2) ^ (n - i) * Rρ.ρ₀ i) 𝔄 →
      h𝒳.IsSourceBound hL 𝔫 ν Y₃ Z 𝔄 H₃ (2 * S.ρ n) ∧ C.M * S.link ≤ B.first S.Cρ S.Kt * S.η := by
  have he : eMc + 2 ≤ C.eM := (Nat.add_le_add_right heMc 2).trans C.eM₂_add_two_le
  have hside := C.nine_mul_add_two_le_pi_side hL he ℓ.ord_le
  have hSn := hS n le_rfl
  have hmargin {T : Finset (Site C.size)}
      (hT : (C.pi n ℓ.ord_le).enlargeSites 1 T ⊆ (C.pi n ℓ.ord_le).unionSites Y) {x y : Site C.size}
      (hx : x ∈ siteNbhd T (9 * (C.L ^ eMc * C.L ^ n))) (hyx : dinf y x ≤ 2) :
      y ∈ (C.pi n ℓ.ord_le).unionSites Y := by
    obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hx
    refine hT ((C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2 ⟨w, hw, ?_⟩))
    have := dinf_triangle y x w
    omega
  have harg := hq.isRegularArgument_of_scaledBounds (hG := hG) subset_rfl ℓ.ord_le
    Label.AreSmallOld.chainNewSeq_Ω_succ hU (Z := (C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y) ∪
        siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₃) (9 * (C.L ^ eMc * C.L ^ n)))
    (α := S.Cρ * S.ρ n) (γ₀ := S.ρ n) (fun x hx y hyx ↦ ?_)
    (fun i hi ↦ (hρ₁ i hi).trans (hSn ▸ mul_le_mul_of_nonneg_left (hmono i hi) S.Cρ.coe_nonneg))
    (fun i hi ↦ hSn ▸ hmono i hi)
  · have hρ := S.move.radius
    rw [hPs] at harg
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := H hB₈ hB₃ hB₃₆ h𝔫 heMc hY₃ hY hsub S hd hε h16 h5 hE hA hwalk hs
      hβ hβ' hδ (by have := mul_nonneg S.Cρ.coe_nonneg hρ; linarith) hρ le_rfl harg
      (hq.isBoxArgument hr hρ₀ hC₃ hbox hz) p hp hp' hpR hΦ hH₃
    refine ⟨h₁, h₂, h₃, h₄, fun {ι a l σ 𝔄} hσ h𝔄 ↦ h₅ 𝔄 fun y hy ↦ ?_⟩
    have hi := h𝒳.sc_le_of_Ω_subset hL (D := h𝒳.chainNewSeq hL) (fun _ ↦ subset_rfl) y
    refine (h𝔄.unitNorm_le_of_mem_plusSites hy).trans (hSn ▸ ?_)
    refine (mul_le_of_le_one_left (Rρ.ρ₀_pos _).le ?_).trans
      (hmono _ hi)
    exact (mul_le_of_le_one_left (by positivity) hσ).trans (pow_le_one₀ (by norm_num) (by norm_num))
  · rcases mem_union.1 hx with hx | hx
    · exact hmargin (by
        rw [CubeGrid.enlargeSites_unionSites]
        exact CubeGrid.unionSites_mono (Cubes.enlargeIter_shrink_subset 1 _))
        (subset_siteNbhd _ _ hx) hyx
    · exact hmargin hsub hx hyx

end CoreLean.WilsonLoop
