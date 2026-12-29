module

public import CoreLean.WilsonLoop.Core.CellInteriorDomain
public import CoreLean.WilsonLoop.Core.ChainCutTrivial
public import CoreLean.WilsonLoop.Core.ChainFieldsNonempty
public import CoreLean.WilsonLoop.Core.ChainFirstDomain
public import CoreLean.WilsonLoop.Core.DensityStepFamily
public import CoreLean.WilsonLoop.Core.StepSupportSets

/-!
# The Dirichlet domains of the three fields of the chain

The three fields of the chain (Core `def:chain-fields`) are formed on Dirichlet domains inside the
supports of their sequences.  Write `D(S)` for a set `S` with `2(R_W + 12)` layers of cubes of side
`M_w a₀`.  The field `𝐇₃` is formed on `D(Ω₁ ∪ 𝒵)` (`Core/ChainFirstDomain.lean`), the field `𝐇₁`,
of the sequence of the label, on `D(Ω₁)`, and the field `𝐇₂`, of the outer part of the cut sequence,
on the cells of the walk grid which lie in `D(Ω₁)` and in `𝒴`.

## Main definitions

* `Label.labelFieldDomain`, `Label.AreSmallOld.secondFieldDomain`: the domains of `𝐇₁` and `𝐇₂`.
* `Label.AreSmallOld.fieldDomains`: the three domains of the chain.

## Main statements

* `Label.labelFieldDomain_subset_support`, `Label.AreSmallOld.firstFieldDomain_subset`,
  `Label.AreSmallOld.secondFieldDomain_subset_inter`: the domains of `𝐇₁`, `𝐇₃` and `𝐇₂` lie in `W`,
  in `W ∪ 𝒵` and in `𝒴`, with the last one in the domain of `𝐇₁`.
* `Label.isWide_labelFieldDomain`, `Label.AreSmallOld.isWide_secondFieldDomain`: they are wide.
* `Label.exists_chainFamilies_fieldDomains`: the families of the chain on the three domains exist,
  with the same numbers and radii as on the torus.

## Implementation notes

* **The domain of `𝐇₂`** is not `D(Ω^c₁ ∩ 𝒴)`, the literal analogue of the others: next to `∂𝒲₂` the
  cut sequence descends to the layer `0`, where nothing makes the averages of `c₃` equal to the
  data.  On the domain here the constraint field vanishes off the bonds of the domain
  (`Core/ChainFieldRowsSupport.lean`).

## References

* Core `def:chain-fields`, `def:chain-members`, `def:chain-sequences`, `lem:chain-sequences`(ii),
  `lem:nested-dirichlet`, `def:dirichlet-domain`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices WalkLocal

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ}

/-- A point of the torus near the cells of `X` lies in the cells of `Y`, if `Y` contains the sites
within the distance `d` of `X`. -/
theorem Scales.mem_toTorus_of_dist_lt {S : Scales} {X Y : Finset (Site S.size)} {d : ℕ}
    (h : DistGE d Yᶜ X) {z y : Tor (ellT S.L S.mT)} (hy : y ∈ S.toTorus X)
    (hzy : dist z y < d * eta S.L S.k) : z ∈ S.toTorus Y := by
  by_contra hz
  exact (Scales.le_dist_of_distGE h (S.compl_toTorus_subset _ hz) hy).not_gt hzy

namespace Label

variable {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-! ### The domain of `𝐇₁` -/

/-- **The Dirichlet domain of `𝐇₁`** (Core `def:chain-fields`, `lem:nested-dirichlet`): the set `Ω₁`
with `2(R_W + 12)` layers of cubes of side `M_w a₀`, for the sequence of the label read with the
block size `M_w = L^{eW}` of the walks, as for a step (Core, after `def:step-setting`). -/
def labelFieldDomain (ℓ : Label C n) {eW : ℕ} (hw : eW ≤ C.eM) (RW : ℕ) :
    Set (Tor (ellT C.L C.mT)) :=
  (ℓ.toDomainSeq.reblock eW hw).toSeqDom.layerDomain (2 * (RW + 12)) (C.toTorus (ℓ.Ω 1))

variable {eW : ℕ} {hw : eW ≤ C.eM} {RW : ℕ}

/-- The domain of `𝐇₁` contains `Ω₁`. -/
theorem toTorus_Ω_one_subset_labelFieldDomain :
    C.toTorus (ℓ.Ω 1) ⊆ ℓ.labelFieldDomain hw RW :=
  SeqDom.subset_layerDomain (S := (ℓ.toDomainSeq.reblock eW hw).toSeqDom)

/-- The cells of the walk grid in the domain of `𝐇₁` make up the domain, for every sequence read
with the block size of the walks. -/
theorem cellInterior_labelFieldDomain {R : ℕ} [NeZero R] {he : eW ≤ C.mT}
    (D : DomainSeq C.toScales eW he R) :
    D.toSeqDom.cellInterior (ℓ.labelFieldDomain hw RW) = ℓ.labelFieldDomain hw RW := by
  rw [DomainSeq.cellInterior_congr D (ℓ.toDomainSeq.reblock eW hw)]
  exact SeqDom.cellInterior_layerDomain

/-- The side `M_w a₀` of the cells of the walks. -/
private theorem collarSide_eq {e R : ℕ} {he : e ≤ C.mT} [NeZero R]
    (D : DomainSeq C.toScales e he R) :
    D.toSeqDom.collarSide = (C.L ^ e : ℕ) * eta C.L C.k := by
  change ((C.L ^ e : ℕ) : ℝ) * sp C.L C.k 0 = _
  rw [sp_eq_natCast_mul_eta, pow_zero, Nat.cast_one, one_mul]

/-- The support contains the points near `Ω₁` (Core `def:label`: `W = Ω₁^∼`). -/
private theorem distGE_compl_support (hn : 1 ≤ n) :
    DistGE (C.L ^ C.eM * C.L) ℓ.supportᶜ (ℓ.Ω 1) := fun x hx y hy ↦ by
  by_contra h
  exact mem_compl.1 hx (ℓ.mem_support_of_dinf_le hn hy (by omega))

/-- **The domain of `𝐇₁` lies in the support `W`** of the label (Core, after `def:chain-members`:
"The operators of the old and of the cut sequence are formed with the Dirichlet domain `W`"), if the
layers and one cube more are thinner than `Ma₁`. -/
theorem labelFieldDomain_subset_support
    (hRW : (2 * (RW + 12) + 1) * C.L ^ eW < C.L ^ C.eM * C.L) :
    ℓ.labelFieldDomain hw RW ⊆ C.toTorus ℓ.support := by
  intro z hz
  obtain ⟨y, hy, hzy⟩ := SeqDom.exists_dist_le_of_mem_layerDomain
    (S := (ℓ.toDomainSeq.reblock eW hw).toSeqDom) hz
  by_cases hn : 1 ≤ n
  · refine Scales.mem_toTorus_of_dist_lt (distGE_compl_support hn) hy (hzy.trans_lt ?_)
    rw [collarSide_eq, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hRW) (eta_pos C.L_pos)
  · rw [support, dite_eq_right hn, Scales.toTorus_univ]
    trivial

/-- **The domain of `𝐇₁` is wide** (Core `def:dirichlet-domain`). -/
theorem isWide_labelFieldDomain (hk : 5 * C.L ≤ 2 * (RW + 12) * C.L ^ eW) :
    (ℓ.toDomainSeq.reblock eW hw).toSeqDom.IsWide (ℓ.labelFieldDomain hw RW) :=
  SeqDom.isWide_layerDomain (S := (ℓ.toDomainSeq.reblock eW hw).toSeqDom) subset_rfl hk

namespace AreSmallOld

variable {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G}

/-- The support of the new sequence contains the points near `Ω₁ ∪ 𝒵`: the sites near `𝒵` lie in
`𝒵` or in `Λ_n ⊆ Ω₁`. -/
private theorem distGE_compl_support_union (h𝒳 : ℓ.AreSmallOld P 𝒳) :
    DistGE (C.L ^ C.eM * C.L) (ℓ.support ∪ ℓ.treatedRegion 𝒳)ᶜ (ℓ.Ω 1 ∪ ℓ.treatedRegion 𝒳) := by
  intro x hx y hy
  by_contra h
  rw [mem_compl, mem_union, not_or] at hx
  by_cases hn : 1 ≤ n
  · rcases mem_union.1 hy with hy | hy
    · exact hx.1 (ℓ.mem_support_of_dinf_le hn hy (by omega))
    · rcases h𝒳.mem_treatedRegion_or_mem_Λ_of_le hy (x := x) (by unfold CubeSystem.M; omega)
        with h | h
      · exact hx.2 h
      · exact hx.1 (Λ_subset_support ℓ hn le_rfl h)
  · exact hx.1 (by rw [support, dite_eq_right hn]; exact mem_univ x)

/-- **The domain of `𝐇₃` lies in `W ∪ 𝒵`**, the support of the new sequence (Core, after
`def:chain-members`), if the layers and one cube more are thinner than `Ma₁`. -/
theorem firstFieldDomain_subset (hRW : (2 * (RW + 12) + 1) * C.L ^ eW < C.L ^ C.eM * C.L) :
    h𝒳.firstFieldDomain hL hw RW ⊆ C.toTorus (ℓ.support ∪ ℓ.treatedRegion 𝒳) := fun z hz ↦ by
  obtain ⟨y, hy, hzy⟩ := exists_dist_le_of_mem_firstFieldDomain hz
  refine Scales.mem_toTorus_of_dist_lt (distGE_compl_support_union h𝒳) hy (hzy.trans_lt ?_)
  rw [collarSide_eq, ← mul_assoc]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hRW) (eta_pos C.L_pos)

/-! ### The domain of `𝐇₂` -/

/-- **The Dirichlet domain of `𝐇₂`** (Core `def:chain-fields`, `lem:nested-dirichlet`): the cells of
side `M_w a₀` which lie in the domain of `𝐇₁` and in `𝒴`, for the outer part of the cut sequence
read with the block size `M_w = L^{eW}` of the walks. -/
def secondFieldDomain (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G) {eW : ℕ}
    (hw : eW ≤ 𝔟.eMc) (RW : ℕ) : Set (Tor (ellT C.L C.mT)) :=
  outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom.cellInterior
    (ℓ.labelFieldDomain (hw.trans 𝔟.eMc_le_eM) RW ∩ C.toTorus (ℓ.chainOuterRegion P 𝒳))

variable {hw' : eW ≤ 𝔟.eMc}

/-- The domain of `𝐇₂` lies in that of `𝐇₁` and in `𝒴`. -/
theorem secondFieldDomain_subset_inter : h𝒳.secondFieldDomain hL 𝔟 hw' RW ⊆
    ℓ.labelFieldDomain (hw'.trans 𝔟.eMc_le_eM) RW ∩ C.toTorus (ℓ.chainOuterRegion P 𝒳) :=
  SeqDom.cellInterior_subset (S := outerWalkSeq[h𝒳, hL, 𝔟, hw'].toSeqDom)

/-- **The sites of `Ω₁ ∩ 𝒴` lie in the domain of `𝐇₂`**: both sets of the intersection are unions of
cells of the walk grid. -/
theorem emb_mem_secondFieldDomain {x : Site C.size} (hx : x ∈ ℓ.Ω 1)
    (hY : x ∈ ℓ.chainOuterRegion P 𝒳) : C.emb x ∈ h𝒳.secondFieldDomain hL 𝔟 hw' RW := by
  have he : eW ≤ C.eM := hw'.trans 𝔟.eMc_le_eM
  refine (outerWalkSeq[h𝒳, hL, 𝔟, hw'].emb_mem_cellInterior_inter_iff).2 ⟨?_, ?_⟩
  · rw [cellInterior_labelFieldDomain]
    exact toTorus_Ω_one_subset_labelFieldDomain (hw := he) (Scales.emb_mem_toTorus.2 hx)
  · have h := outerWalkSeq[h𝒳, hL, 𝔟, hw'].cellInterior_toTorus
      (h𝒳.isUnion_chainNbhd_of_le (he.trans (Nat.le_add_right _ _)) _ 2).compl
    exact h.ge (Scales.emb_mem_toTorus.2 hY)

/-- The first domain of the outer part has the distance `M_c a₁` from the complement of `𝒴` (Core
`lem:chain-sequences`(ii)). -/
private theorem distGE_chainNbhd_chainOuterSeq (hM₁ : 0 < 𝔟.M₁) :
    DistGE (C.L ^ (𝔟.eMc + 1)) (ℓ.chainOuterRegion P 𝒳)ᶜ (outerSeq[h𝒳, hL, 𝔟].Ω 1) := by
  intro x hx y hy
  rw [h𝒳.chainOuterSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le le_rfl, mem_inter] at hy
  have he : 𝔟.eMc + 1 ≤ C.eM := (Nat.le_succ _).trans 𝔟.eMc_add_two_le
  rw [compl_chainOuterRegion] at hx
  rcases h𝒳.distGE_of_mem_chainCutΩ_one hM₁ he hy.1 with h | h
  · exact h x hx y (mem_singleton_self y)
  · exact absurd (mem_singleton_self y) (disjoint_left.1 (h.disjoint (pow_pos C.L_pos _)) hy.2)

/-- **The domain of `𝐇₂` is wide** (Core `def:dirichlet-domain`), since `Ω^c₁ ∩ 𝒴` lies in `Ω₁` and
has the distance `M_c a₁` from `∂𝒲₂` (Core `lem:chain-sequences`(ii)). -/
theorem isWide_secondFieldDomain (hk : 5 * C.L + C.L ^ eW ≤ 2 * (RW + 12) * C.L ^ eW)
    (h12 : 12 ≤ C.L ^ eW) (hM₁ : 0 < 𝔟.M₁) :
    outerWalkSeq[h𝒳, hL, 𝔟, hw'].toSeqDom.IsWide (h𝒳.secondFieldDomain hL 𝔟 hw' RW) := by
  refine SeqDom.isWide_cellInterior (S := outerWalkSeq[h𝒳, hL, 𝔟, hw'].toSeqDom)
    fun z y hy hzy ↦ ?_
  change y ∈ C.toTorus (outerSeq[h𝒳, hL, 𝔟].Ω 1) at hy
  have hη := eta_pos (k := C.k) C.L_pos
  have h : dist z y ≤ (5 * C.L + C.L ^ eW : ℕ) * eta C.L C.k := by
    refine hzy.trans_eq ?_
    rw [collarSide_eq]
    change 5 * sp C.L C.k 1 + _ = _
    rw [sp_eq_natCast_mul_eta]
    push_cast
    ring
  constructor
  · refine SeqDom.mem_layerDomain (S := (ℓ.toDomainSeq.reblock eW _).toSeqDom)
      (Scales.toTorus_mono (h𝒳.chainOuterSeq_Ω_one_subset hL 𝔟.M₁_le 𝔟.eMc_add_two_le) hy)
        (h.trans ?_)
    rw [collarSide_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hη.le
  · refine Scales.mem_toTorus_of_dist_lt (distGE_chainNbhd_chainOuterSeq hM₁) hy (h.trans_lt ?_)
    refine mul_lt_mul_of_pos_right (Nat.cast_lt.2 ?_) hη
    have h₁ := Nat.pow_le_pow_right C.L_pos hw'
    rw [pow_succ]
    nlinarith only [h₁, h12, hL]

/-! ### The three domains -/

/-- **The Dirichlet domains of the three fields of the chain** (Core `def:chain-fields`,
`lem:nested-dirichlet`), for the block size `M_w = L^{eW}` and the radius `R_W` of the walks. -/
def fieldDomains (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G) {eW : ℕ}
    (hw : eW ≤ 𝔟.eMc) (RW : ℕ) : FieldDomains C where
  new := h𝒳.firstFieldDomain hL (hw.trans 𝔟.eMc_le_eM) RW
  outer := h𝒳.secondFieldDomain hL 𝔟 hw RW
  label := ℓ.labelFieldDomain (hw.trans 𝔟.eMc_le_eM) RW

/-- **The three domains are wide unions of cells of the walk grid** (Core
`def:dirichlet-domain`). -/
theorem isDirichlet_fieldDomains (hk : 5 * C.L + C.L ^ eW ≤ 2 * (RW + 12) * C.L ^ eW)
    (h12 : 12 ≤ C.L ^ eW) (hM₁ : 0 < 𝔟.M₁) :
    (h𝒳.fieldDomains hL 𝔟 hw' RW).IsDirichlet h𝒳 hL 𝔟 hw' where
  grid_new hM hR := SeqDom.gridDirichlet_layerDomain hM hR
  isWide_new := SeqDom.isWide_layerDomain
    (S := newWalkSeq[h𝒳, hL, hw'.trans 𝔟.eMc_le_eM].toSeqDom)
    (Scales.toTorus_mono (chainNewSeq_Ω_one_subset (h𝒳 := h𝒳) (hL := hL)))
    ((Nat.le_add_right _ _).trans hk)
  grid_outer hM hR := SeqDom.gridDirichlet_cellInterior hM hR
  isWide_outer := isWide_secondFieldDomain hk h12 hM₁
  grid_label hM hR := SeqDom.gridDirichlet_layerDomain hM hR
  isWide_label := isWide_labelFieldDomain ((Nat.le_add_right _ _).trans hk)

end AreSmallOld

/-- **The families of the three sequences of the chain exist on their Dirichlet domains** (Core
`def:chain-fields`, `def:parameter-operators`(i), `prop:parameter-field`), with the walk radius
`R_W = 200L`, under the conditions of `Label.exists_chainFamilies_on_readsCurrent`.  With them the
families exist on the torus too, for the same numbers `W` and the same radii `a₃`, `a₅`, as the
comparison of the fields in `Core/ChainFieldsNested.lean` asks. -/
theorem exists_chainFamilies_fieldDomains [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ} (hodd : Odd L) (hL₀ : 28 ≤ L) :
    ∃ w₀ : ℕ, ∀ w, w₀ ≤ w → ∃ (W : LocalisationWalkConstants L) (r₃ r₅ : ℝ → ℝ), W.w = w ∧
      ∀ {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
        (𝔟 : BoundaryParams C G) {κ : ℝ}, C.L = L → 1 ≤ κ → 0 < 𝔟.M₁ →
        (W.data 0).IsBlockSize 1 (L ^ 𝔟.eMc) →
        (W.data 𝔟.eMc).IsBlockSize κ (L ^ C.eM) →
        ∀ {γ : ℝ}, 0 < γ → γ ≤ W.γ₀ → γ * Real.exp (112 * κ) ≤ W.c₁₂ →
        ∃ hw : W.w ≤ 𝔟.eMc,
          (∃ E : ChainFamilies h𝒳 hL 𝔟 κ (h𝒳.fieldDomains hL 𝔟 hw (200 * L)),
            E.IsSupplied W γ ∧ E.IsPairFunction ∧ E.label.ReadsCurrent ∧
              E.HasRadii (r₃ κ) (r₅ κ)) ∧
          ∃ E' : ChainFamilies h𝒳 hL 𝔟 κ, E'.IsSupplied W γ ∧ E'.IsPairFunction ∧
            E'.label.ReadsCurrent ∧ E'.HasRadii (r₃ κ) (r₅ κ) := by
  obtain ⟨w₀, h⟩ := exists_chainFamilies_on_readsCurrent hG hodd hL₀
  refine ⟨w₀, fun w hw ↦ ?_⟩
  obtain ⟨W, r₃, r₅, hW, H⟩ := h w hw
  refine ⟨W, r₃, r₅, hW, fun {C _ _ _ _} h𝒳 hL 𝔟 {_} hCL hκ hM₁ hMc hM {_} hγ hγ₀ hγκ ↦ ?_⟩
  obtain ⟨hwc, h𝒟⟩ := H h𝒳 hL 𝔟 hCL hκ hMc hM hγ hγ₀ hγκ
  have h12 : 12 ≤ C.L ^ W.w := hCL ▸ W.twelve_le
  have hk : 5 * C.L + C.L ^ W.w ≤ 2 * (200 * L + 12) * C.L ^ W.w := by
    rw [hCL] at h12 ⊢
    nlinarith only [h12, hL₀]
  exact ⟨hwc, h𝒟 _ (AreSmallOld.isDirichlet_fieldDomains hk h12 hM₁),
    h𝒟 _ FieldDomains.isDirichlet_torus⟩

end Label

end CoreLean.WilsonLoop
