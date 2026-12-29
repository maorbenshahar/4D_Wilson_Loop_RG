module

public import CoreLean.WilsonLoop.Core.ThirdPairBaseBounds
public import CoreLean.WilsonLoop.Core.ThirdPairBaseFamilyLabel

/-!
# The third pair on a common boundary

## Main definitions

* `ThirdPairData.baseForm` represents the third pair on the earlier domain.
  It continues the frame on missing bonds read from the later enlargement.

## Main statements

* `IsThirdPairOperation.baseForm_boundary` gives the first condition at a site
  where a translated bond can leave the earlier domain.
* `baseForm_eq_form` recovers the unmodified logarithm under the old collar condition.

## Implementation notes

In Core `prop:third-pair-base` the configuration determines the form on bonds
of `Y₁` only. The ambient `unitNorm` of `def:chain-base`(iii) also reads bonds
outside it. For centres in the later `Y₃` all reads are internal. On its enlargement
we specify the extension explicitly. This does not assert locality of `unitNorm`.

## References

Core `eq:third-pair-base`, `prop:third-pair`(i), `prop:membership-through`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports SmallFieldBlocks LatticeKappa

variable {N : ℕ} {G : GaugeGroup N} {S : Scales}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace ThirdPairData

variable (D : ThirdPairData N S) (Y X : Finset (Site S.size)) (A : Form1 N S.size)

/-- The logarithm of Core `eq:third-pair-base` before the axial gauge.
On missing bonds based within one step of `X = Y₃^{♭∼}` use the transformed
frame. All bonds of `Y = Y₁` keep the original logarithm. -/
def baseForm : Form1 N S.size := fun μ x ↦
  if (μ, x) ∈ bondsIn Y ∨ x ∉ siteNbhd X 1 then D.form μ x else AdF1 D.boxGauge A μ x

/-- On the bonds of the third pair the continuation is immaterial. -/
theorem baseForm_eqOnBondsIn : EqOnBondsIn Y (D.baseForm Y X A) D.form :=
  fun _ hb ↦ ite_eq_left (.inl hb)

variable {Y X}

/-- With the two extra steps of the original Lean `prop:third-pair-base`,
the two representatives coincide on the whole lattice. -/
theorem baseForm_eq_form (h : siteNbhd X 2 ⊆ Y) : D.baseForm Y X A = D.form := by
  funext μ x
  refine ite_eq_left (or_iff_not_imp_right.2 fun hx ↦ ?_)
  have hx' := not_not.mp hx
  exact mem_bondsIn.2 ⟨h (siteNbhd_mono Subset.rfl (by decide) hx'),
    h (mem_siteNbhd_of_dinf_le hx' (dinf_self_add_unit x μ) le_rfl)⟩

end ThirdPairData

/-- The two conditions of Core `eq:base` agree when all bonds read in the ball
lie in the set of agreement, including both ends of every translated bond. -/
theorem IsTwoUnitBoundAt.congr_bonds {U : Config N S.size} {A B : Form1 N S.size}
    {a b β m : ℝ} {x : Site S.size} {Y : Finset (Site S.size)}
    (h : IsTwoUnitBoundAt S U A a b β x m) (hb : 0 ≤ b)
    (he : EqOnBondsIn Y A B)
    (hy : ∀ z, S.spacing 0 * dinf x z ≤ b + 2 * S.spacing 0 → z ∈ Y) :
    IsTwoUnitBoundAt S U B a b β x m := by
  refine h.congr hb fun p hp μ ↦ ?_
  have hm (z) (hz : dinf p z ≤ 2) : z ∈ Y := by
    have hd : (dinf x z : ℝ) ≤ d1 x p + 2 := by
      exact_mod_cast (dinf_triangle x p z).trans (Nat.add_le_add (dinf_le_d1 _ _) hz)
    apply hy
    linarith [mul_le_mul_of_nonneg_left hd (S.spacing_pos 0).le]
  have he' (z) (hz : dinf p z ≤ 1) : A μ z = B μ z :=
    he (μ, z) (mem_bondsIn.2 ⟨hm z (by omega), hm _ ((dinf_triangle p z _).trans
      ((Nat.add_le_add_left (dinf_self_add_unit z μ) _).trans (by omega)))⟩)
  exact ⟨rfl, he' p (by simp), fun i ↦ he' _ (dinf_self_add_unit p i)⟩

/-- The minimiser family of Core `prop:third-pair-base` depends on the
configuration only on the bonds of the smaller domain. -/
theorem LocalisedSetting.IsMinimiserFamily.congr_config
    [NeZero N] [CompactSpace G.carrier]
    {e e' f f' R R' T T' : ℕ} [NeZero R'] {he : e ≤ S.mT} {he' : e' ≤ S.mT}
    {hf : f ≤ S.mT} {hf' : f' ≤ S.mT} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {𝔖 : LocalisedSetting he R he' R'} {𝔖₂ : LocalisedSetting hf T hf' T'}
    {r a γ ε : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {Z : MinimiserCentre G S}
    {P sℝ : Set E} {W W' : E → Config N S.size} {g : E → Site S.size → GLN}
    (h : 𝔖₂.IsMinimiserFamily 𝔖 hr hG a Z γ ε P sℝ W g)
    (heq : ∀ p, EqOnBondsIn 𝔖₂.Y (W' p) (W p)) :
    𝔖₂.IsMinimiserFamily 𝔖 hr hG a Z γ ε P sℝ W' g where
  gauge_mem := h.gauge_mem
  norm_gauge_sub_one_le := h.norm_gauge_sub_one_le
  analyticOnNhd_config b hb := by
    simp only [fun p ↦ heq p b hb]
    exact h.analyticOnNhd_config b hb
  analyticOnNhd_gauge := h.analyticOnNhd_gauge
  real_subset := h.real_subset
  gauge_mem_carrier := h.gauge_mem_carrier
  exists_data p hp := by
    obtain ⟨V, hV, hd, hw⟩ := h.exists_data p hp
    exact ⟨V, hV, hd, fun b hb ↦ (heq p b hb).trans (hw b hb)⟩
  eq_zero := h.eq_zero

namespace Label.IsThirdPairOperation

variable [NeZero N] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx} {eMc : ℕ}
  {hG : G.LieInput} {β β' t e eb α₀ : ℝ} {cr W₁ V : Config N C.size}
  {H₁ H₂ y₁ S₀ T₁ A H : Form1 N C.size} {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {w : Site C.size → G.carrier}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {D : ThirdPairData N C.toScales}

local notation "Y₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y
local notation "hole" => Label.chainNbhd ℓ P.toOperationParams 𝒳 2

/-- **First condition at a common boundary** in Core `prop:third-pair-base`.
A site missing a neighbour within two steps is far from the hole. The first
bound there is exactly that of the frame, with no change of unit or constant. -/
theorem baseForm_boundary
    (h : ℓ.IsThirdPairOperation P 𝒳 Y hG eMc β β' t e eb α₀ cr W₁ V H₁ H₂ y₁ S₀ T₁ A H v w h₀ D)
    (hL : 28 ≤ C.L) {A₁ : Form1 N C.size}
    (hW : EqOnBondsIn (Y₁ \ hole) W₁ (expMul (C.spacing 0 : ℂ) A₁ D.base))
    (hA : ∀ b ∈ bondsIn (Y₁ \ hole), C.spacing 0 * ‖A₁ b.1 b.2‖ < Real.log 2)
    {X : Finset (Site C.size)} {x : Site C.size} (hx : x ∈ X) (hy : x ∈ Y₁)
    (hout : ¬ ∀ z, dinf x z ≤ 2 → z ∈ Y₁) (a : ℝ) :
    x ∉ siteNbhd hole ((9 * C.L ^ eMc - 2) * C.L ^ P.oldOrder n) ∧
    unitNorm D.gaugeField (D.baseForm Y₁ X A₁) a x = unitNorm D.base A₁ a x := by
  obtain ⟨h₁, h₂, h₃⟩ := thirdPair_numbers (C := C) n P (by omega) h.fourteen_le h.eMc_add_two_le
  have hfar : x ∉ siteNbhd hole ((9 * C.L ^ eMc - 2) * C.L ^ P.oldOrder n) := by
    intro hn
    apply hout
    intro z hz
    exact (mem_inter.1 (h.areSmallOld.mem_thirdBox_of_dinf_le h.isUnionOfComponents hy hn
      (z := z) (by rw [tsub_mul, mul_assoc]; omega))).1
  have hD := h.isThirdPairData
  have hv := h.isSecondBoxes.gauge_mem
  have h8 (z) (hz : dinf x z ≤ 2) :
      z ∉ siteNbhd D.hole (8 * C.L ^ eMc * C.L ^ P.oldOrder n) := by
    rw [hD.hole_eq]
    refine h.notMem_siteNbhd_of_spacing_le hL hfar (le_refl _) ?_
    have hd : (dinf x z : ℝ) ≤ 2 := by exact_mod_cast hz
    linarith [mul_le_mul_of_nonneg_left hd (C.spacing_pos 0).le,
      (h.areSmallOld.chainOldSeq hL).spacingAt_pos x]
  have he := (hD.eq_frame_of_far hG hv h.isThirdPairInput.third_eq
    (hD.hole_eq ▸ hW) (hD.hole_eq ▸ hA)).2.2.2
  have hf (μ z) (hz : dinf x z ≤ 1) :
      D.baseForm Y₁ X A₁ μ z = AdF1 D.boxGauge A₁ μ z := by
    have hz' : z ∈ siteNbhd X 1 := mem_siteNbhd.2 ⟨x, hx, by rwa [dinf_comm]⟩
    unfold ThirdPairData.baseForm
    split
    · next hb =>
      obtain ⟨hz₀, hz₁⟩ := mem_bondsIn.1 (hb.resolve_right (not_not.mpr hz'))
      exact he (μ, z) (mem_bondsIn.2 ⟨mem_sdiff.2 ⟨hz₀, h8 z (by omega)⟩,
        mem_sdiff.2 ⟨hz₁, h8 _ ((dinf_triangle x z _).trans
          ((Nat.add_le_add_left (dinf_self_add_unit z μ) _).trans (by omega)))⟩⟩)
    · rfl
  have hu (μ) : D.gaugeField μ x = D.base.gauge D.boxGauge μ x := by
    apply ThirdPairData.gaugeField_eq_gauge
    · rw [hD.radius_eq]; exact h8 _ (by simp)
    · rw [hD.radius_eq]; exact h8 _ ((dinf_self_add_unit x μ).trans (by decide))
  refine ⟨hfar, ?_⟩
  rw [unitNorm_congr_form hf, ← unitNorm_gauge (U := D.base) (u := D.boxGauge) a
    (G.unitary _ (hD.boxGauge_mem hv x))]
  simp only [unitNorm, gradU, Dfw, hu]

end Label.IsThirdPairOperation

end CoreLean.WilsonLoop
