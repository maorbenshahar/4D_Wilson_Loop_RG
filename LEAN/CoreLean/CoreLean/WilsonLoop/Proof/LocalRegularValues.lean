module

public import CoreLean.WilsonLoop.Proof.FirstLayerAction
public import CoreLean.WilsonLoop.Proof.RegularCellBox
public import CoreLean.WilsonLoop.Proof.RegularNearSum

/-!
# The local estimates of the values of the regular sums — Core `sec:regular-values`

The proof of Core `thm:inductive`(iii) for the first family (`sec:regular-values`) splits the
regular sum into the sums over the cells `□` of the scale `j` and the remainder of the counterterm
at the boundary.  The far domains of a cell are bounded in `Proof/RegularCellDomains.lean`, the sum
over the cells in `Core/RegularCellSum.lean`.  This file bounds the rest, for **every density of the
Core** (`Density.IsDensity`) whose backgrounds are regular fields with a small constant.

## Main definitions

* `RegularFamily.HasLocalCellBound`: the two local estimates for a cell.
* `CoreTerm.HasLocalRegularValues`: the local estimates at the backgrounds of a term.

## Main statements

* `Label.hasUnitPlaquetteBound_of_mem_regularFields`: a field of `𝔘_{W⁺}(α)`, `α` small, has
  plaquettes of at most `(a₀/a_i)²` in the layer `i`.
* `exists_hasLocalRegularValues_of_isDensity`: the local estimates for the terms of a density, from
  the action of the first two layers, the gauge of a cell and the near sum.

Two statements are open:

* `RegularFamily.SumCovariant.isCovariantFamily`: `def:regular-terms`(iv) at the minimal
  configurations in the axial gauge.
* `Label.HasUnitPlaquetteBound.hasBoundaryActionBound`: the remainder of the counterterm.

## Implementation notes

The estimates read a density through the clauses of `Density.IsDensity`, its coefficients and the
regularity of its backgrounds, and not the run which forms it.

## References

* Core `thm:inductive`(iii), `eq:theorem-two`, `sec:regular-values`, `lem:cell-smooth`,
  `def:regular-terms`(iv), `lem:cell-energy`, `thm:minimiser`, `prop:history-regular`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField Blocks

variable {N : ℕ}

/-! ### The local estimates -/

/-- The two local estimates for a cell (Core `sec:regular-values`): at the first two layers
bound its base point actions. At subsequent layers use the gauge and the reading of
`lem:cell-smooth` with the same bound `R`. -/
def RegularFamily.HasLocalCellBound {C : CubeSystem} {n j : ℕ} {hj : j ≤ C.k} {G : GaugeGroup N}
    (E : RegularFamily N (C.pi j hj) (C.cells j hj)) (a : ℝ) (hG : G.LieInput) (β : ℝ)
    (ℓ : Label C n) (b : (C.pi j hj).Idx) (U : Config N C.size) (R : ℝ) : Prop :=
  (ℓ.cellLayer hj b < j + 2 →
    ‖(β : ℂ) * ∑ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites b),
      weightedAction ((C.cells j hj).hat z) U‖ ≤ R) ∧
  (j + 2 ≤ ℓ.cellLayer hj b → ∃ u : Site C.size → G.carrier,
    (∀ X ∈ Cubes.domains (C.pi j hj).num, ∀ hX : (C.pi j hj).unionSites X ⊆ ℓ.lowerCellCube hj b,
      ∀ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X),
        E X (((PairOn.ofCurrent a hG (ℓ.lowerCellCube hj b) U).gauge fun x ↦
            u x).interiorPart.restrict
          hX) z = E X (PairOn.ofCurrent a hG _ U) z) ∧
    ‖E.nearCellSum β b (ℓ.cellReach hj b) (PairOn.ofCurrent a hG (ℓ.lowerCellCube hj b) U) u‖ ≤ R)

/-- Both readings bound the local part of the cell sum (Core `eq:cell-smooth`). -/
theorem RegularFamily.HasLocalCellBound.norm_localCellSum_le {C : CubeSystem} {n j : ℕ}
    {hj : j ≤ C.k} {G : GaugeGroup N} {E : RegularFamily N (C.pi j hj) (C.cells j hj)}
    {a β R : ℝ} {hG : G.LieInput} {ℓ : Label C n} {b : (C.pi j hj).Idx} {U : Config N C.size}
    (h : E.HasLocalCellBound a hG β ℓ b U R) : ‖E.localCellSum a hG β ℓ b U‖ ≤ R := by
  rcases lt_or_ge (ℓ.cellLayer hj b) (j + 2) with hb | hb
  · rw [localCellSum_of_lt hb, norm_neg]
    exact h.1 hb
  · obtain ⟨u, he, hu⟩ := h.2 hb
    rwa [localCellSum_eq_nearCellSum hb u he]

/-- The estimates still needed at the backgrounds of a term (Core `eq:theorem-two`):
the boundary action and each local sum, before adding the far domains. -/
def CoreTerm.HasLocalRegularValues {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [NeZero N]
    [CompactSpace G.carrier] (t : CoreTerm C G n) (c : DensityConstants C G)
    (D : DensityCouplings N C) (B β' : ℝ) : Prop :=
  ∀ x ∈ t.history, t.testFunction c x ≠ 0 →
    D.HasBoundaryActionBound t.label (t.backgroundConfig x) B ∧
      ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → ∀ b ∈ (C.pi j hj).inner (t.label.innerΛ j hj),
        (D.E j hj).HasLocalCellBound (C.spacing 0) c.hG (D.β j) t.label b (t.backgroundConfig x)
          (B * (C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ (t.label.cellLayer hj b - j))⁻¹ ^ (4 + β'))

/-! ### The plaquettes of a regular field -/

section Plaquettes

variable {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- **The plaquettes of a regular field in the units of the layers** (Core `sec:regular-values`,
"The background"): a field of `𝔘_{W⁺}(α)`, continued to the torus by any field, has plaquettes of at
most `(a₀/a_i)²` at the sites of the layer `i ≥ 1`, if `L² α ≤ 1`.  The factor `L²` is that of the
plaquettes which cross to the layer `i - 1`. -/
theorem Label.hasUnitPlaquetteBound_of_mem_regularFields {hG : G.LieInput} {α : ℝ} (hα : 0 ≤ α)
    (hα₁ : (C.L : ℝ) ^ 2 * α ≤ 1) {U : SupportField G ℓ.supportPlus}
    (hU : U ∈ regularFields ℓ.toDomainSeq ℓ.supportPlus hG α) (V : GField G C.size) :
    ℓ.HasUnitPlaquetteBound (U.extend V) := by
  intro x hx μ ν hμν
  have h₁ : 1 ≤ ℓ.toDomainSeq.toDomSeq.sc x := ℓ.le_sc_iff.2 hx
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le' h₁
  have hik : i ≤ C.k := by
    have := (ℓ.sc_le x).trans ℓ.ord_le
    omega
  have hsub : plaqCorners x μ ν ⊆ ℓ.supportPlus ∩ ℓ.toDomainSeq.Ω i := fun y hy ↦ by
    have hx' := mem_plaqCorners_self x μ ν
    refine mem_inter.2 ⟨ℓ.mem_supportPlus_of_dinf_le hx ?_, ℓ.le_sc_iff.1 ?_⟩
    · exact (dinf_le_one_of_mem_plaqCorners hμν.ne hy hx').trans
        (Nat.succ_le_of_lt (Nat.mul_pos two_pos (Nat.mul_pos (pow_pos C.L_pos _) C.L_pos)))
    · have := ℓ.toDomainSeq.toDomSeq.sc_le_succ_of_mem_plaqCorners ℓ.one_le_toDomSeq_RM hμν.ne
        hy hx'
      omega
  refine (plaqDev_extend_le_of_mem_regularFields ℓ.toDomainSeq hG hα hU V hik hsub).trans ?_
  have hL : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  rw [C.toScales.spacing_zero_div_sq_eq_inv, hi]
  calc α * (((C.L : ℝ) ^ 2) ^ i)⁻¹
      = (C.L : ℝ) ^ 2 * α * ((C.L : ℝ) ^ (i + 1))⁻¹ ^ 2 := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hα₁

/-- **The boundary estimate with the first coefficient** (Core `sec:regular-values`, "The
counterterm by base points"): for a separated label and coefficients `|β_j| ≤ Bβ` any constant which
is at least `24 Bβ` serves.

*Proof in the Core.*  A site of the layer `i ≥ j` contributes at most `3 L^{-4i}`.  The sites of the
layer `i` in `Ω^∼ ∖ Ω` lie in `N_i` cells of `L^{4i}` sites.  Those of `Ω` lie within `L^j` of the
complement of a cell of the layer `i`, since `Ω ∩ Γ_i` is a union of cells
(`Label.IsValueRegion.isUnion_layerOf`): these are at most `8 L^{-(i-j)} L^{4i}` sites of it. -/
theorem Label.HasUnitPlaquetteBound.hasBoundaryActionBound [NeZero N] {U : GField G C.size}
    (h : ℓ.HasUnitPlaquetteBound U) (hs : ℓ.Separated) {D : DensityCouplings N C} {Bβ B : ℝ}
    (hβ : ∀ j, 1 ≤ j → j ≤ n → |D.β j| ≤ Bβ) (hB : 24 * Bβ ≤ B) :
    D.HasBoundaryActionBound ℓ U.toConfig B := by
  sorry

end Plaquettes

/-! ### The covariance of the first family -/

section Density

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The total of a covariant family of regular terms is covariant** (Core `def:regular-terms`(iv),
as `lem:cell-energy` uses it): if the sums of a family of regular terms on the spaces
`𝔘^c_{j+1}(X; α₀, α₁)` are invariant under the isometries of the torus at the minimal configurations
for small data (`SumCovariant`), then its total at the minimal configurations `U_{j+1}(e^{iB})` in
the axial gauge is invariant near `B = 0` under the symmetries of `T^{(j+1)}`.

*Proof in the Core.*  A symmetry `h` of `T^{(j+1)}` lifts to an isometry `r` of the torus.  The
configurations `U_{j+1}(e^{iB})` and `U_{j+1}(e^{ihB})` are minimal for small data, their pairs lie
in the spaces, and `U_{j+1}(e^{ihB})` is a gauge transform of `r U_{j+1}(e^{iB})`
(`thm:minimiser`(ii)); the terms are gauge invariant. -/
theorem RegularFamily.SumCovariant.isCovariantFamily [ConnectedSpace G.carrier] {C : CubeSystem}
    {j : ℕ} {hj : j + 1 ≤ C.k} {P : PairSpaceParams N C G}
    {P₀ : DerivedConstants P.setting.hG C.L}
    {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)} {α₀ α₁ E₀ κ : ℝ}
    {c : DensityConstants C G} (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀)
    (hβ : P.βd ≤ P₀.βb) (hL : 28 ≤ C.L) (H : c.minimiser.IsMinimalOrbit c.hr c.hG) (hα₀ : 0 < α₀)
    (hα₁ : 0 < α₁)
    (hE : E.IsRegular G (fun X ↦ pairSpace P (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)
      E₀ κ)
    (hs : E.SumCovariant c.hG hj c.a₀v
      (fun X ↦ pairSpace P (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀)) :
    c.IsCovariantFamily hj E := by
  sorry

/-- **The local bounds of Core `sec:regular-values` for a density.**  There is a number `m₀`, which
depends on `G` and `L` only, such that for all numbers of the spaces of pairs and constants `K` of
the densities, with `M = L^{eM}`, `eM ≥ m₀`, there are `η > 0` and `B(β') ≥ 0` with the following
property.  Let `ϱ` be a density of the Core (`Density.IsDensity`) of the order `n` on an admitted
torus, with these constants and with coefficients of the reference length `ℓ_𝕋/2`.  Then a term of
`ϱ` with a separated label, whose backgrounds lie in `𝔘_{W⁺}(η)` if `n ≥ 1`, has the local bounds
(`CoreTerm.HasLocalRegularValues`) with `B(β')` for every `β' ∈ (0, β_d]`. -/
theorem exists_hasLocalRegularValues_of_isDensity [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    {L : ℕ} [NeZero L] (hL : 49 ≤ L) :
    ∃ m₀ : ℕ, ∀ {P₀ : DerivedConstants G.lieInput_of_compactSpace L}, P₀.Good → ∀ {βd : ℝ},
      βd ≤ P₀.βb → ∀ (Br : ℝ) (mc : ℕ) {eM : ℕ}, m₀ ≤ eM → ∀ K : DensityConstructionConstants,
      polarisationKappa ≤ K.κ →
    ∃ (η : ℝ) (B : ℝ → ℝ), 0 < η ∧ (∀ β', 0 ≤ B β') ∧
      ∀ {PC : ParameterConstants L} (S : PC.TubeSetting), S.Admits → S.cubeSystem.eM = eM →
      ∀ {c : DensityConstants S.cubeSystem G} {ĝ : ℕ → ℝ}, c.IsConstructionConstants K ĝ →
        c.minimiser.IsMinimalOrbit c.hr c.hG →
      ∀ {Pp : PairSpaceParams N S.cubeSystem G} {ref : ℕ → ℝ} {derivedOver relicFamilies},
        Pp.HasNumbers P₀ βd Br mc →
      ∀ {n : ℕ} {ϱ : Density S.cubeSystem G n},
        ϱ.IsDensity c (DensitySpaces.core Pp ref derivedOver relicFamilies) →
        ϱ.couplings.HasReferenceCoefficients c K.refCoeff (S.cubeSystem.size / 2) n →
      ∀ i, (ϱ.term i).label.Separated →
        (1 ≤ n → ∀ x ∈ (ϱ.term i).history, (ϱ.term i).testFunction c x ≠ 0 →
          (ϱ.term i).background x ∈ regularFields (ϱ.term i).label.toDomainSeq
            (ϱ.term i).label.supportPlus c.hG η) →
      ∀ β' ∈ Set.Ioc 0 βd, (ϱ.term i).HasLocalRegularValues c ϱ.couplings (B β') β' := by
  obtain ⟨m₀, Hgauge⟩ := exists_hasCurrentGauge_of_mem_regularFields (G := G)
    G.lieInput_of_compactSpace (le_trans (by norm_num) hL : 16 ≤ L)
  refine ⟨m₀, fun {P₀} hP₀ {βd} hβd Br mc {eM} heM K hκ ↦ ?_⟩
  obtain ⟨Cβ, hCβ, Hβ⟩ := DensityConstants.exists_norm_familyCoeff_le (le_trans (by norm_num) hL)
    hP₀ eM K.terms.ᾱ₀_pos K.terms.ᾱ₁_pos
  obtain ⟨t, ht, B, hB, Hnear⟩ := exists_nearCellBound hsimple hL hP₀ hβd Br mc eM K hκ
  obtain ⟨α, hα, Hgauge⟩ := Hgauge (hβd.trans_lt P₀.βb_lt_one) ht.1 heM
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hE₀ := K.terms.E₀_pos
  set A := (Cβ + |K.refCoeff|) * K.terms.E₀
  have hA : 0 ≤ A := by positivity
  -- the constants of the boundary, of the first two layers and of the other cells
  refine ⟨min α ((L : ℝ) ^ 2)⁻¹, fun β' ↦ 24 * A + 48 * A * (L : ℝ) ^ 5 + B β',
    lt_min hα (by positivity), fun β' ↦ by have := hB β'; positivity, ?_⟩
  intro PC S hS he c ĝ hK hc Pp ref d r hPp n ϱ hϱ href i hs hreg β' hβ' x hx hχ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun j _ h₁ h₀ ↦ absurd (h₁.trans h₀) (by norm_num),
      fun j _ h₁ h₀ ↦ absurd (h₁.trans h₀) (by norm_num)⟩
  have hU := hreg hn x hx hχ
  have hη : 0 < min α ((L : ℝ) ^ 2)⁻¹ := lt_min hα (by positivity)
  have hreg' {j : ℕ} (hj : j + 1 ≤ S.k) (hjn : j + 1 ≤ n) := hϱ.regular _ hj (Nat.succ_pos j) hjn
  have hsum {j : ℕ} (hj : j + 1 ≤ S.k) (hjn : j + 1 ≤ n) :=
    hϱ.regular_sum _ hj (Nat.succ_pos j) hjn
  have hcoef {j : ℕ} (hj : j + 1 ≤ S.k) (hjn : j + 1 ≤ n) := href.β_le j hj hjn
  unfold DensitySpaces.regularPairs at hreg' hsum
  simp only [hK.ᾱ₀_eq, hK.ᾱ₁_eq, hK.E₀_eq, hK.κ_eq] at hreg' hsum hcoef
  have hβA : ∀ j, 1 ≤ j → j ≤ n → |ϱ.couplings.β j| ≤ A := by
    intro j hj₁ hjn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj₁
    have hj : j + 1 ≤ S.k := hjn.trans (ϱ.term i).label.ord_le
    exact (hcoef hj hjn).abs_le (by positivity) hE₀.le
      (Hβ _ rfl he c hc Pp hPp.sameNumbers (hPp.βd_eq.trans_le hβd) hj _
        (le_polarisationKappa.trans hκ) (hreg' hj hjn))
  have hunit : (ϱ.term i).label.HasUnitPlaquetteBound ((ϱ.term i).backgroundField x) :=
    Label.hasUnitPlaquetteBound_of_mem_regularFields hη.le
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (mul_inv_cancel₀ (pow_pos hL₀ 2).ne')) hU _
  have hB' := hB β'
  refine ⟨hunit.hasBoundaryActionBound hs hβA (by nlinarith [mul_nonneg hA (pow_pos hL₀ 5).le]), ?_⟩
  intro j hj hj₁ hjn b hb
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj₁
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · refine (hunit.norm_sum_hat_le hj₁ (hβA _ hj₁ hjn)
      (hβ'.2.trans (hβd.trans P₀.βb_lt_one.le)) hb hi).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (by positivity)
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right hB')
  · have hpair := (Hgauge rfl he (ϱ.term i).label hi
      (((ϱ.term i).label.Ω_one_subset_support (hj₁.trans hjn)).trans
        (ϱ.term i).label.support_subset_supportPlus)
      (regularFields_mono (min_le_left _ _) hU) (ϱ.term i |>.data x).background β' hβ').isSmoothPair
        ((ϱ.term i).isGField_backgroundConfig x) ht.1.le hβ'
    have hcov := (hsum hj hjn).isCovariantFamily hP₀ hPp.sameNumbers (hPp.βd_eq.trans_le hβd)
      (le_trans (by norm_num) hL) hc K.terms.ᾱ₀_pos K.terms.ᾱ₁_pos (hreg' hj hjn)
    have hmem := ((hϱ.term i).backgroundIn x hx hχ).regular ⟨j, hjn⟩
    obtain ⟨u, heval, hnear⟩ := Hnear β' hβ' S hS he c hc Pp hPp hj _ (hreg' hj hjn) hcov
      (hcoef hj hjn) _ _ (fun X hX hΛ ↦ by
        rw [← hK.ᾱ₀_eq, ← hK.ᾱ₁_eq]
        exact (hmem X hX hΛ _ (Set.mem_insert _ _)).1) b hi hpair
    refine ⟨u, heval, hnear.trans ?_⟩
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (by positivity)
    exact le_add_of_nonneg_left (by positivity)

end Density

end WilsonLoop

end CoreLean
