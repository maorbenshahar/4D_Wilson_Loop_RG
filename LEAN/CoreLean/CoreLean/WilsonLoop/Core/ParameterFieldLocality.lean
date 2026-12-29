module

public import CoreLean.WilsonLoop.Core.ParameterFamilySource
public import CoreLean.WilsonLoop.Core.ParamFieldRead

/-!
# The functions with parameters on a component of their set

The members of the families of Core `prop:parameter-field` have a centre `Y`, where the parameters
are one, and a finite set `σ` of further cubes with their parameters.  This file changes the centre
and the set `σ`: the cubes of the centre may be counted in `σ`, the cubes with the parameter zero
may be left out, and on a part which splits the set `Y(σ)` for the walks the function is the one
formed with the cubes of this part (Core `prop:parameter-field`(iv)).

## Main definitions

* `ParameterFamilies.HasLocalSources`: the last statement for the functions with a source, as a
  condition on the families.

## Main statements

* `ParameterFamilies.sourceSolution_val_congr`: the functions read the centre and the parameters
  through the set `Y(σ)` and the parameters of the walks only.
* `ParameterFamilies.walkParam_biUnion_cell`: a centre which is a union of cubes is a set of cubes
  with the parameter one.
* `ParameterFamilies.solution_eq_of_subset`: cubes with the parameter zero may be left out.
* `ParameterFamilies.solution_apply_eq_of_splitBy`: **the function on a part which splits its set**
  (Core `prop:parameter-field`(iv)).

## Implementation notes

`ParameterFamilies` gives the independence of the cubes with the parameter zero for the source of
the quadruple only, from which the statement without a source is proved here.  For a general source
it is the condition `HasLocalSources`.

## References

* Core `def:parameter-operators`(i), (ii), `prop:parameter-field`(iv), (vi), (vii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ParameterFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies PartitionUnity

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}
  {ΩD : Set (Tor (ellT T.L T.mT))}
  {E : ParameterFamilies T hG m n κ ΩD} {Yc Yc' : Set (Tor (ellT T.L T.mT))}
  {σ σ' : Finset (Tor (ellT T.L T.mT))} {s s' : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N}
  {𝔧 : Form1 N (SequenceAverages.N0 T)} {𝔟 : LBond T → Matrix (Fin N) (Fin N) ℂ}

local notation "Torus" => Tor (ellT T.L T.mT)

/-! ### The change of the centre -/

omit [NeZero N] in
private theorem zSigma_congr {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {Ω : Set Torus}
    {hD : GridDirichlet T hM hR Ω} (hY : region T m n Yc σ = region T m n Yc' σ') :
    ZSigma hD m n Yc σ = ZSigma hD m n Yc' σ' := by
  have hY' : YSigma (S := T) m n Yc σ = YSigma (S := T) m n Yc' σ' := congrArg (T.ef ⁻¹' ·) hY
  simp only [ZSigma, hY']

private theorem paramTripleOps_congr {t t' : Torus → ℂ}
    (hw : walkParam (hD := E.hD) (RW := E.RW) m n Yc t = walkParam m n Yc' t') (Z : Set Torus) :
    paramTripleOps hG Z m n Yc E.ωH E.KH E.ω₀ E.K₀ E.ωT E.KT t Φ =
      paramTripleOps hG Z m n Yc' E.ωH E.KH E.ω₀ E.K₀ E.ωT E.KT t' Φ := by
  unfold paramTripleOps opParam
  rw [hw]

/-- The source term reads the centre and the parameters through the set `Y(σ)` and the parameters
of the walks only (Core `def:parameter-operators`(ii)). -/
theorem force_val_congr (hY : region T m n Yc σ = region T m n Yc' σ')
    (hw : walkParam (hD := E.hD) (RW := E.RW) m n Yc (extendParam σ fun c ↦ s c) =
      walkParam m n Yc' (extendParam σ' fun c ↦ s' c)) :
    (E.force Yc σ s Φ 𝔧).val = (E.force Yc' σ' s' Φ 𝔧).val := by
  simp only [force, operators, paramTripleOps_congr hw]
  rw [zSigma_congr hY]

/-- The functions read the centre and the parameters through the set `Y(σ)` and the parameters of
the walks only (Core `def:parameter-operators`(ii)). -/
theorem sourceSolution_val_congr (hY : region T m n Yc σ = region T m n Yc' σ')
    (hw : walkParam (hD := E.hD) (RW := E.RW) m n Yc (extendParam σ fun c ↦ s c) =
      walkParam m n Yc' (extendParam σ' fun c ↦ s' c)) :
    (E.sourceSolution Yc σ s Φ 𝔧 𝔟).val = (E.sourceSolution Yc' σ' s' Φ 𝔧 𝔟).val := by
  simp only [sourceSolution, force, operators, paramFieldSrc, paramTripleOps_congr hw]
  rw [zSigma_congr hY]

/-- The bound of the data and of the source term reads the centre and the parameters in this way
too. -/
theorem IsSmallSource.congr {a : ℝ} (h : E.IsSmallSource Yc σ s Φ a 𝔧 𝔟)
    (hY : region T m n Yc σ = region T m n Yc' σ')
    (hw : walkParam (hD := E.hD) (RW := E.RW) m n Yc (extendParam σ fun c ↦ s c) =
      walkParam m n Yc' (extendParam σ' fun c ↦ s' c)) :
    E.IsSmallSource Yc' σ' s' Φ a 𝔧 𝔟 := by
  have hle := h.le
  rw [force_val_congr hY hw, zSigma_congr hY] at hle
  exact ⟨fun c hc ↦ h.mem c (zSigma_congr hY ▸ hc), hle⟩

/-- **The cubes of the centre are cubes with the parameter one** (Core
`def:parameter-operators`(i)): the parameters of the walks for the centre `⋃ A` are those without a
centre, with the parameters `1` on `A`. -/
theorem walkParam_biUnion_cell {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {Ω : Set Torus}
    {hD : GridDirichlet T hM hR Ω} {RW : ℕ} (hmn : m + n ≤ T.mT + T.k) {A : Finset Torus}
    (hA : (A : Set Torus) ⊆ Lat (ellT T.L T.mT) (piSide (S := T) m n)) (ω : RWalk hD RW) :
    walkParam m n (region T m n ∅ A) (extendParam σ fun c ↦ s c) ω =
      walkParam m n ∅ (extendParam (A ∪ σ) fun c ↦ A.piecewise 1 s c) ω := by
  have hself (c : Torus) : c ∈ cell (piSide (S := T) m n) c := by
    rw [mem_cell, sub_self, norm_zero]
    exact div_nonneg (piSide_pos m n).le zero_le_two
  rw [walkParam_eq_prod hmn, walkParam_eq_prod hmn]
  refine Finset.prod_subset_one_on_sdiff (fun c hc ↦ ?_) (fun c hc ↦ ?_) fun c hc ↦ ?_
  · rw [Set.Finite.mem_toFinset] at hc ⊢
    exact ⟨⟨hc.1.1, fun h ↦ h (hself c)⟩, hc.2⟩
  · rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hc
    obtain ⟨⟨hcL, x, hx, hxc⟩, hc⟩ := hc
    have hcA : c ∈ A := by
      have h : cell (piSide (S := T) m n) c ⊆ region T m n ∅ A := by
        by_contra h
        exact hc ⟨⟨hcL.1, h⟩, x, hx, hxc⟩
      obtain h | h := h hxc
      · exact h.elim
      obtain ⟨d, hd, hxd⟩ := Set.mem_iUnion₂.1 h
      exact cell_unique hmn hcL.1 (hA hd) hxc hxd ▸ hd
    simp [extendParam, hcA]
  · rw [Set.Finite.mem_toFinset] at hc
    have hcA : c ∉ A := fun h ↦ hc.1.2
      ((Set.subset_biUnion_of_mem (u := cell (piSide (S := T) m n)) h).trans Set.subset_union_right)
    simp [extendParam, hcA]

/-- The set of a field with a centre which is a union of cubes. -/
theorem region_region (A σ : Finset Torus) :
    region T m n (region T m n ∅ A) σ = region T m n ∅ (A ∪ σ) := by
  simp only [region, Set.empty_union, Finset.coe_union, Set.biUnion_union]

/-! ### Fewer cubes -/

/-- Smallness with a factor is smallness with any smaller one. -/
theorem IsSmallData.anti {a b : ℝ} (h : E.IsSmallData Yc σ b 𝔟) (hab : a ≤ b) :
    E.IsSmallData Yc σ a 𝔟 where
  mem := h.mem
  le := le_trans (by
    have := retainedTripleSetLayerNorm_nonneg (ZSigma E.hD m n Yc σ) _ (fun _ ↦ zero_le_one)
      (rowsOf _ 𝔟)
    gcongr) h.le

/-- Smallness with a factor is smallness with any smaller one, for data and a source. -/
theorem IsSmallSource.anti {a b : ℝ} (h : E.IsSmallSource Yc σ s Φ b 𝔧 𝔟) (hab : a ≤ b) :
    E.IsSmallSource Yc σ s Φ a 𝔧 𝔟 where
  mem := h.mem
  le := le_trans (by
    have h₁ := retainedTripleSetLayerNorm_nonneg (ZSigma E.hD m n Yc σ) _ (fun _ ↦ zero_le_one)
      (rowsOf _ 𝔟)
    have h₂ := landauFieldNorm_nonneg Φ.U _ (fun _ ↦ zero_le_one) (E.force Yc σ s Φ 𝔧).val
    gcongr) h.le

/-- Data which are small on `Z(σ)` are small on the smaller set `Z(σ')`. -/
theorem IsSmallData.mono {a : ℝ} (ha : 0 ≤ a) (h : E.IsSmallData Yc σ a 𝔟) (hσ : σ' ⊆ σ) :
    E.IsSmallData Yc σ' a 𝔟 := by
  have hZ : ZSigma E.hD m n Yc σ' ⊆ ZSigma E.hD m n Yc σ := ZSigma_mono (Finset.coe_subset.2 hσ)
  refine ⟨fun c hc ↦ h.mem c (hZ hc), le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h.le⟩
  refine (retainedTripleSetLayerNorm_le _ _ _
    (retainedTripleSetLayerNorm_nonneg _ _ (fun _ ↦ zero_le_one) _)).2 fun c ↦ ?_
  exact (retainedTripleSetLayerNorm_le _ _ (rowsOf (ZSigma E.hD m n Yc σ) 𝔟)
    (retainedTripleSetLayerNorm_nonneg _ _ (fun _ ↦ zero_le_one) _)).1 le_rfl ⟨c.val, hZ c.prop⟩

/-- The parameters and the quadruple of a function are those of a function with fewer cubes. -/
theorem IsDefinedAt.mono (h : E.IsDefinedAt Yc σ s Φ) (hσ : σ' ⊆ σ) : E.IsDefinedAt Yc σ' s Φ where
  cells := (Finset.coe_subset.2 hσ).trans h.cells
  norm_lt c hc := h.norm_lt c (hσ hc)
  lie := h.lie
  skew := h.skew
  adm := h.adm.mono (YSigma_mono (Finset.coe_subset.2 hσ))

/-- **The cubes on which the parameters vanish may be left out** (Core `prop:parameter-field`, the
independence of the set with which `𝓗(s; 𝔟)` is formed). -/
theorem solution_eq_of_subset (h : E.IsDefinedAt Yc σ s Φ) (h𝔟 : E.IsSmallData Yc σ 1 𝔟)
    (hσ : σ' ⊆ σ) (h0 : ∀ c ∈ σ, c ∉ σ' → s c = 0) :
    (E.solution Yc σ s Φ 𝔟).val = (E.solution Yc σ' s Φ 𝔟).val := by
  classical
  -- `PFMono` asks for data with values in `𝔤ᶜ` on all bonds
  set 𝔟₀ : LBond T → Matrix (Fin N) (Fin N) ℂ :=
    fun c ↦ if c.val.2.1 ∈ ZSigma E.hD m n Yc σ then 𝔟 c else 0 with h𝔟₀
  have hrow {τ : Finset Torus} (hτ : τ ⊆ σ) :
      rowsOf (ZSigma E.hD m n Yc τ) 𝔟₀ = rowsOf (ZSigma E.hD m n Yc τ) 𝔟 :=
    funext fun c ↦ ite_eq_left (ZSigma_mono (Finset.coe_subset.2 hτ) c.prop)
  have hm := E.mono Yc σ h.cells Φ.U _ h.lie h.skew
  rw [Quad.move_zero_eq] at hm
  have hm' := hm h.adm 𝔟₀ (fun c ↦ ?_) (fun τ hτ ↦ ?_) (σ'.subtype (· ∈ σ)) (fun c ↦ s c)
    (fun c ↦ h.norm_lt c c.prop) fun c hc ↦ h0 c c.prop fun h ↦ hc (Finset.mem_subtype.2 h)
  · have hσ' : finT (σ'.subtype (· ∈ σ)) = σ' := Finset.subtype_map_of_mem fun c hc ↦ hσ hc
    dsimp only at hm'
    rw [hσ', hrow subset_rfl, hrow hσ] at hm'
    exact hm'
  · simp only [h𝔟₀]
    split
    · next hc => exact h𝔟.mem c hc
    · exact (G.lieCSubmodule hG).zero_mem
  · rw [hrow hτ]
    simpa using (h𝔟.mono zero_le_one hτ).le

/-! ### The components -/

/-- **The function on a part of its set reads the parameters of this part only** (Core
`prop:parameter-field`(iv)): if the cubes of `σ'` split `Y(σ)`, the function on them is that
formed with `σ'` alone. -/
theorem solution_apply_eq_of_splitBy (h : E.IsDefinedAt ∅ σ s Φ) (h𝔟 : E.IsSmallData ∅ σ 1 𝔟)
    (hσ : σ' ⊆ σ) (hsplit : SplitBy (hD := E.hD) (RW := E.RW) (YSigma (S := T) m n ∅ σ)
      (YSigma (S := T) m n ∅ σ')) {x : Site (SequenceAverages.N0 T)}
    (hx : T.ef x ∈ region T m n ∅ σ') (μ : Fin 4) :
    (E.solution ∅ σ s Φ 𝔟).val μ x = (E.solution ∅ σ' s Φ 𝔟).val μ x := by
  classical
  set s₀ : Torus → ℂ := σ'.piecewise s 0 with hs₀
  have h₀ : E.IsDefinedAt ∅ σ s₀ Φ := ⟨h.cells, fun c hc ↦ ?_, h.lie, h.skew, h.adm⟩
  · have hc := E.pf ∅ σ h.cells Φ.U (fun c ↦ s c) _ h.lie h.skew
    rw [Quad.move_zero_eq] at hc
    have h4 := (hc h.adm fun c ↦ h.norm_lt c c.prop).2.2.2.1 (region T m n ∅ σ') Φ.U (fun c ↦ s₀ c)
      _ h.lie h.skew
    rw [Quad.move_zero_eq] at h4
    have h5 := h4 h.adm (fun c ↦ h₀.norm_lt c c.prop) hsplit
      ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩ (fun c hc hcC ↦ ?_)
      (rowsOf _ 𝔟) (rowsOf _ 𝔟) (fun c ↦ h𝔟.mem _ c.prop) (fun c ↦ h𝔟.mem _ c.prop)
      (by simpa using h𝔟.le) (by simpa using h𝔟.le) rfl
    · have h6 := congrFun (congrFun h5 μ) x
      simp only [formP, ite_eq_left hx] at h6
      refine h6.symm.trans ?_
      have h7 := solution_eq_of_subset h₀ h𝔟 hσ fun c _ hc ↦ Finset.piecewise_eq_of_notMem _ _ _ hc
      refine (congrFun (congrFun h7 μ) x).trans ?_
      have h8 : extendParam σ' (fun c ↦ s₀ c) = extendParam σ' fun c ↦ s c :=
        extendParam_congr fun c hc ↦ Finset.piecewise_eq_of_mem _ _ _ hc
      simp only [solution, sourceSolution, force, operators, h8]
    · obtain ⟨y, hyC, hyc⟩ := hcC
      obtain hy | hy := hyC
      · exact hy.elim
      obtain ⟨d, hd, hyd⟩ := Set.mem_iUnion₂.1 hy
      obtain rfl := cell_unique E.le_top hc.1 (h.cells (hσ hd)).1 hyc hyd
      simp [extendParam, hσ hd, s₀, Finset.mem_coe.1 hd]
  · by_cases hc' : c ∈ σ'
    · simpa [s₀, hc'] using h.norm_lt c hc
    · simpa [s₀, hc'] using Real.exp_pos κ

variable (E) in
/-- **The functions with a source are local on the components of their set** (Core
`prop:parameter-field`(iv), (vii)): on cubes `σ'` which split `Y(σ)`, the function `𝓗_𝔧(s; 𝔟)` is
that formed with `σ'` alone.  For the source of the quadruple itself this is
`solution_apply_eq_of_splitBy`, which holds for all families.  For another source it is a property
of the families: `ParameterFamilies.mono` is stated for the source of the quadruple only. -/
structure HasLocalSources : Prop where
  /-- Data and a source term which are small on `Y(σ)` are small on a part which splits it. -/
  isSmallSource : ∀ ⦃σ σ' : Finset Torus⦄ ⦃s : Torus → ℂ⦄ ⦃Φ : Quad T N⦄,
    E.IsDefinedAt ∅ σ s Φ → σ' ⊆ σ →
    SplitBy (hD := E.hD) (RW := E.RW) (YSigma (S := T) m n ∅ σ) (YSigma (S := T) m n ∅ σ') →
    ∀ ⦃a : ℝ⦄, 0 ≤ a → ∀ ⦃𝔧 : Form1 N (SequenceAverages.N0 T)⦄
      ⦃𝔟 : LBond T → Matrix (Fin N) (Fin N) ℂ⦄,
      E.IsSmallSource ∅ σ s Φ a 𝔧 𝔟 → E.IsSmallSource ∅ σ' s Φ a 𝔧 𝔟
  /-- The function on the part is that formed with its cubes alone. -/
  apply_eq : ∀ ⦃σ σ' : Finset Torus⦄ ⦃s : Torus → ℂ⦄ ⦃Φ : Quad T N⦄,
    E.IsDefinedAt ∅ σ s Φ → σ' ⊆ σ →
    SplitBy (hD := E.hD) (RW := E.RW) (YSigma (S := T) m n ∅ σ) (YSigma (S := T) m n ∅ σ') →
    ∀ ⦃𝔧 : Form1 N (SequenceAverages.N0 T)⦄ ⦃𝔟 : LBond T → Matrix (Fin N) (Fin N) ℂ⦄,
      E.IsSmallSource ∅ σ s Φ 1 𝔧 𝔟 → ∀ ⦃x : Site (SequenceAverages.N0 T)⦄,
      T.ef x ∈ region T m n ∅ σ' → ∀ μ,
        (E.sourceSolution ∅ σ s Φ 𝔧 𝔟).val μ x = (E.sourceSolution ∅ σ' s Φ 𝔧 𝔟).val μ x

end CoreLean.WilsonLoop.ParameterFamilies

end
