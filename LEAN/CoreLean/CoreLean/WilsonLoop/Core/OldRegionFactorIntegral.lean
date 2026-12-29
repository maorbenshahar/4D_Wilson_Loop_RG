module

public import CoreLean.WilsonLoop.Core.ComponentFactorIntegral
public import CoreLean.WilsonLoop.Core.OldRegionFactor
public import CoreLean.WilsonLoop.Core.OldRegionFields

/-!
# The integral of the old region — Core `lem:old-region-factor`

* `Label.OldRegionFields.oldRegionIntegral` is the number `𝔔_X` of `prop:lumped-real`.
* `Label.HasOldRegionFactorBound.oldRegionIntegral_le` deduces the second display from the first
  with the same error. The comparison of the relic weights and admission of the outer value are
  explicit inputs. The order-`h` term is supplied by the caller, as in `def:component-measure`.
* `Label.OldRegionFields.exists_componentProjection` identifies the measure of the old component
  in the fields of `ofComponentForm` when `Z = Z_h ∩ X`.

We use the one-sided Tonelli inequality and the essential supremum of `def:component-factor`.
No measurability of the infimum of the actions or of the suprema of the relic terms is needed.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace CoreLean.WilsonLoop.Label

variable {N n : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]
  {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {t : CoreTerm C G (P.oldOrder n)} {f : t.ComponentForm} {Z : t.label.largeComponents}
  {O : ℓ.OldRegionFields G P X}

namespace OldRegionFields

/-- The fields of `Z` in `λ_h` have law `τ⁰_Z` and give the data of the ancestor
(Core `def:component-measure`, `lem:old-region-factor`). -/
structure IsComponentProjection (O : ℓ.OldRegionFields G P X) (f : t.ComponentForm)
    (Z : t.label.largeComponents) (e : O.Φ ≃ᵐ f.Φ Z) : Prop where
  preserving : MeasurePreserving e O.τ (f.τ Z)
  data : ∀ p, ∃ x : t.Field, t.data x = O.data p ∧ (f.split x).2 Z = e p.2

/-- The product in `ofComponentForm` has just one index when the old region is one component
(Core `lem:old-region-factor`). Evaluation at that index is the desired projection. -/
theorem exists_componentProjection (hf : f.StateLocal) (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hA : ℓ.ExtendsIn t.label ((C.pi n ℓ.ord_le).unionSites X)) (base : f.Fields)
    (hZ : (C.pi _ t.label.ord_le).unionSites Z.1 =
      t.label.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X) :
    ∃ e, (ofComponentForm f hf hX hA base).IsComponentProjection f Z e := by
  classical
  let I := {Y : t.label.largeComponents //
    (C.pi _ t.label.ord_le).unionSites Y.1 ⊆ (C.pi n ℓ.ord_le).unionSites X}
  have hZX := hZ.subset.trans inter_subset_right
  let _ : Unique I :=
    { default := ⟨Z, hZX⟩
      uniq := fun Y ↦ by
        refine Subtype.ext (Subtype.ext ?_)
        change Y.1.1 = Z.1
        by_contra hne
        obtain ⟨x, hx⟩ := CubeGrid.unionSites_nonempty.2 (nonempty_of_mem_largeComponents Y.1.2)
        exact disjoint_left.1 (disjoint_unionSites_of_mem_largeComponents Y.1.2 Z.2 hne) hx
          (hZ.symm.subset (mem_inter.2
            ⟨unionSites_subset_Z_of_mem_largeComponents Y.1.2 hx, Y.2 hx⟩)) }
  refine ⟨MeasurableEquiv.piUnique (fun Y : I ↦ f.Φ Y.1),
    measurePreserving_piUnique (fun Y : I ↦ f.τ Y.1), fun p ↦ ?_⟩
  refine ⟨f.fibrePoint (fun Y ↦
    if h : (C.pi _ t.label.ord_le).unionSites Y.1 ⊆ (C.pi n ℓ.ord_le).unionSites X
    then p.2 ⟨Y, h⟩ else base Y)
    (fun b ↦ if h : b.1 ∈ ℓ.oldHaarBonds P.toOperationParams X then p.1 ⟨b, h⟩ else 1), rfl, ?_⟩
  simp only [DensityTerm.ComponentForm.fibrePoint, MeasurableEquiv.apply_symm_apply,
    dite_eq_left hZX]
  rfl

variable [NeZero N]

/-- The old action with the sign and relic contributions of `eq:lumped-real` (Core). -/
def oldExponent (O : ℓ.OldRegionFields G P X) (𝔫 : StageNumbers C G)
    (φ : ℕ → Site C.size → ℝ) (Ĉ : O.Φ → ℝ)
    (p : (ℓ.oldHaarBonds P.toOperationParams X → G.carrier) × O.Φ) : ℝ :=
  -(weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator
    (invCouplingSq 𝔫.g φ n)) ((ℓ.boxHalfMinimiser P X 𝔫 (O.data p)).extend
      (O.data p).background).toConfig).re + Ĉ p.2

/-- The number `𝔔_X` of Core `prop:lumped-real`, with the sum `Ĉ` of relic suprema. -/
def oldRegionIntegral (O : ℓ.OldRegionFields G P X) (𝔫 : StageNumbers C G)
    (φ : ℕ → Site C.size → ℝ) (Ĉ : O.Φ → ℝ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (ℓ.boxHalfFactorAt P X 𝔫 (O.data p)) *
    ENNReal.ofReal (Real.exp (O.oldExponent 𝔫 φ Ĉ p)) ∂O.fieldMeasure

end OldRegionFields

variable [NeZero N] {c : DensityConstants C G} {he : c.minimiser.eM₁ ≤ C.mT + C.k}
  {g : ℕ → ℝ} {ω : ℝ} {φ : ℕ → Site C.size → ℝ}

open DensityTerm.ComponentForm

/-- Core `lem:old-region-factor`, second display. On the support of the test the outer value
must be admitted and the relic exponentials must be bounded by the ancestor's factors.
In the ordinary case with unit component weight only the relic comparison is substantive.
The exceptional case uses the splitting of `def:component-factor`. -/
theorem HasOldRegionFactorBound.oldRegionIntegral_le
    (h : ℓ.HasOldRegionFactorBound P X c he g ω) (hω : 0 ≤ ω)
    (hℓ : ℓ.Separated) (hφ : ℓ.AreCutoffs φ)
    (hA : ℓ.ExtendsIn t.label ((C.pi n ℓ.ord_le).unionSites X))
    (hZ : (C.pi _ t.label.ord_le).unionSites Z.1 ⊆
      t.label.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X)
    (hcut : ∀ i, 1 ≤ i → i ≤ P.oldOrder n → ∀ x ∈ (C.pi _ t.label.ord_le).unionSites Z.1,
      t.action.cutoff i x = φ i x)
    {e : O.Φ ≃ᵐ f.Φ Z} (hp : O.IsComponentProjection f Z e)
    (T : f.OuterSplitting c Z) (S : DensitySpaces N C)
    (w : f.Φ Z → (t.haarBonds → G.carrier) → ℝ≥0) (Ĉ : O.Φ → ℝ)
    (hw : ∀ U, ∃ V, ∀ y, ℓ.boxHalfFactorAt P X (c.stageNumbers g) (O.data (U, y)) ≠ 0 →
      OuterSplitting.IsOuterValue (c := c) (Z := Z) f (T.equiv (e y)).1 V ∧
      ENNReal.ofReal (Real.exp (Ĉ y)) ≤ f.relicFactor S Z (e y) * w (e y) V) :
    O.oldRegionIntegral (c.stageNumbers g) φ Ĉ ≤
      ENNReal.ofReal (Real.exp ω) * T.componentFactor S he (2 * P.aStar) g w := by
  unfold OldRegionFields.oldRegionIntegral OldRegionFields.fieldMeasure
  refine (lintegral_prod_le _).trans ?_
  refine lintegral_le_const (ae_of_all _ fun U ↦ ?_)
  obtain ⟨V, hV⟩ := hw U
  rw [hp.preserving.symm.lintegral_map_equiv, T.measurePreserving.symm.lintegral_map_equiv]
  refine (lintegral_prod_le _).trans ?_
  refine le_trans ?_ (mul_le_mul_right
    (OuterSplitting.lintegral_iSup_le_componentFactor (T := T) V) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun Vo ↦ ?_
  by_cases hv : OuterSplitting.IsOuterValue (c := c) (Z := Z) f Vo V
  · refine le_trans ?_ (mul_le_mul_right (le_iSup_of_le hv le_rfl) _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ψ ↦ ?_
    let y := e.symm (T.equiv.symm (Vo, ψ))
    by_cases hχ : ℓ.boxHalfFactorAt P X (c.stageNumbers g) (O.data (U, y)) = 0
    · simp [y] at hχ
      simp [hχ]
    refine (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (softChi_mem_Icc _ _).2)).trans ?_
    obtain ⟨x, hx, hz⟩ := hp.data (U, y)
    have ha := componentExponent_le (f := f) (Z := Z) (c := c) (heM₁ := he)
      (a := 2 * P.aStar) (g := g) x
    rw [hx, hz] at ha
    have hb := ha.trans (h _ hχ _ hA _ hZ _ _ hφ hcut)
    have hr := (hV y hχ).2
    simp only [y, MeasurableEquiv.apply_symm_apply] at hb hr
    rw [OldRegionFields.oldExponent, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
      factorIntegrand, mul_assoc _ (f.relicFactor ..), ← mul_assoc]
    refine mul_le_mul' ?_ hr
    have h₀ := EReal.coe_ennreal_le_coe_ennreal_iff.2 hb
    rw [EReal.coe_ennreal_ofReal, max_eq_left] at h₀
    · rw [show ∀ a : ℝ, -a = ω + -(a + ω) from fun a ↦ by ring,
        Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact mul_le_mul' le_rfl (by
        rw [← EReal.exp_coe, EReal.coe_neg]
        exact EReal.exp_monotone (EReal.neg_le_neg_iff.2 h₀))
    · exact_mod_cast add_nonneg (by
        rw [← regionAction_plaquettesIn_univ]
        exact regionAction_nonneg (fun p _ ↦ Set.indicator_nonneg
          (fun z _ ↦ hℓ.invCouplingSq_nonneg hφ g z) _)
          (GField.isGaugeField_toConfig _)) hω
  · refine le_trans (lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun ψ ↦ ?_)).le bot_le
    have hz : ℓ.boxHalfFactorAt P X (c.stageNumbers g)
        (O.data (U, e.symm (T.equiv.symm (Vo, ψ)))) = 0 := by
      by_contra hχ
      exact hv (by simpa using (hV _ hχ).1)
    simp [hz]

end CoreLean.WilsonLoop.Label
