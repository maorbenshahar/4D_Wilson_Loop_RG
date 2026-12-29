module

public import CoreLean.WilsonLoop.Core.BoundaryFieldThird
public import CoreLean.WilsonLoop.Core.ChainCollars
public import CoreLean.WilsonLoop.Core.ThirdConfigDomains

/-!
# The layers of a domain of the chain outside the old regions

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:chain-pair` and the proof of
`lem:third-exists`.  The sequence of the label, the old sequence and the sequence of the second
link, localised to a domain, differ in the treated components `X` only, and there only in
`X^{∼-2} = X ∖ Ω_n`.  So the units of the last two links are the same at every site off the sets
`X^{∼-2}`.  The outer bonds of a domain `Y₁` which contains the components it meets lie near the
complement of `Y₁`, hence off the sets `X^{∼-1}`.

## Main definitions and statements

* `CoreLean.WilsonLoop.Label.HasChainCollars.distGE`: `Y₁` has the distance `(7M_c + 3)a_n` from the
  complement of `Y₂`, for either grid of `Y₁`; it is the form in which the collar is used.
* `CoreLean.WilsonLoop.Label.AreSmallOld.mem_chainOldΩ_iff_of_forall_notMem`,
  `mem_outerSeqOn_Ω_iff_labelSeqOn_of_forall_notMem`: the domains of the three sequences agree off
  the sets `X^{∼-2}`.
* `CoreLean.WilsonLoop.Label.boundaryStrip`: the sites of `Y₁` within `6M_c a_n` of its complement.
* `CoreLean.WilsonLoop.Label.boundaryLayer`: a union of cells of `T^{(n)}` in this strip, which
  contains the blocks of the outer bonds of `Y₁`
  (`bondCells_subset_boundaryLayer_of_mem_layerBonds_labelSeqOn`).

## References

* Core, `def:chain-pair`, `def:chain-sequences`, `def:localised-sequence`, `lem:third-exists`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

open Blocks

/-- `6M_c + 2 ≤ M` for `M_c = L^{e_{Mc}}` with `e_{Mc} + 2 ≤ e_M`. -/
theorem _root_.CoreLean.WilsonLoop.CubeSystem.six_mul_pow_add_two_le_M {C : CubeSystem}
    (hL : 28 ≤ C.L) {e : ℕ} (he : e + 2 ≤ C.eM) : 6 * C.L ^ e + 2 ≤ C.M := by
  have h₁ : C.L ^ (e + 2) ≤ C.M := Nat.pow_le_pow_right C.L_pos he
  have h₂ : 1 ≤ C.L ^ e := Nat.one_le_pow _ _ C.L_pos
  have h₃ : C.L ^ e * 8 ≤ C.L ^ e * C.L ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
  rw [pow_add] at h₁
  omega

/-! ### The distance of a domain of the chain from the complement of the next one -/

section Collar

variable {T Y : Finset (Site C.size)} {𝔟 : BoundaryParams C G}

/-- **The layer of cubes about a set gives the distance of `def:chain-pair`** (Core): if
`T^{∼1} ⊆ Y` for the cubes of `π_n`, the distance of `T` from the complement of `Y` is more than
`M a_n`, and `M ≥ L²M_c`. -/
theorem distGE_compl_of_enlargeSites_subset (hL : 11 ≤ C.L) {hn : n ≤ C.k}
    (hT : (C.pi n hn).enlargeSites 1 T ⊆ Y) :
    DistGE ((7 * C.L ^ 𝔟.eMc + 3) * C.L ^ n) T Yᶜ := fun x hx z hz ↦ by
  have hzx : C.M * C.L ^ n < dinf x z := by
    by_contra! h
    exact mem_compl.1 hz (hT ((C.pi n hn).siteNbhd_subset_enlargeSites 1 T
      (mem_siteNbhd.2 ⟨x, hx, by rwa [mul_one, C.pi_side, dinf_comm]⟩)))
  have h₁ : C.L ^ (𝔟.eMc + 2) ≤ C.M := Nat.pow_le_pow_right C.L_pos 𝔟.eMc_add_two_le
  have h₂ : 1 ≤ C.L ^ 𝔟.eMc := Nat.one_le_pow _ _ C.L_pos
  have h₃ := Nat.mul_le_mul_left (C.L ^ 𝔟.eMc) (Nat.mul_le_mul hL hL)
  rw [pow_add, pow_two] at h₁
  have := Nat.mul_le_mul_right (C.L ^ n)
    (by omega : 7 * C.L ^ 𝔟.eMc + 3 ≤ C.M)
  omega

/-- **The distance of `Y₁` from the complement of `Y₂`** (Core, `def:chain-pair`), for either grid
of `Y₁`: "with `dist_∞(Y_1^∼, Y_2^c) ≥ (7M_c + 3)a_n` when `Y_1` uses the finer grid". -/
theorem HasChainCollars.distGE {Y₁ Y₂ Y₃ Y : Finset (Site C.size)}
    (h : ℓ.HasChainCollars 𝔟 Y₁ Y₂ Y₃ Y) (hL : 11 ≤ C.L) :
    DistGE ((7 * C.L ^ 𝔟.eMc + 3) * C.L ^ n) Y₁ Y₂ᶜ :=
  h.first.elim (fun h ↦ distGE_compl_of_enlargeSites_subset hL h.2) fun h ↦
    h.2.2.mono le_rfl (CubeGrid.subset_enlargeSites _ 1 _) subset_rfl

/-- A set at this distance from the complement of `Y` lies in `Y`. -/
theorem subset_of_distGE_compl (hT : DistGE ((7 * C.L ^ 𝔟.eMc + 3) * C.L ^ n) T Yᶜ) : T ⊆ Y :=
  fun x hx ↦ by
    by_contra hxY
    have := hT x hx x (mem_compl.2 hxY)
    have : 0 < (7 * C.L ^ 𝔟.eMc + 3) * C.L ^ n := by have := C.L_pos; positivity
    rw [dinf_self] at *
    omega

/-- **The sites near `T` lie in the domains of the minimal sequence of `Y`** (Core,
`def:minimal-sequence`, `def:chain-pair`), if `T` has the distance `(7M_c + 3)a_n` from the
complement of `Y`, for the orders `m ≤ n` and the sites within `2a_n` of `T`. -/
theorem mem_minimalDomain_of_distGE_compl (hL : 11 ≤ C.L)
    (hT : DistGE ((7 * C.L ^ 𝔟.eMc + 3) * C.L ^ n) T Yᶜ) (hn : n ≤ C.k) {x y : Site C.size}
    (hy : y ∈ T) (hxy : dinf x y ≤ 2 * C.L ^ n) {m : ℕ} (hm : m ≤ n) :
    x ∈ minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ Y m := by
  refine CubeSystem.mem_minimalDomain_of_le_dinf hL 𝔟.M₁_le 𝔟.eMc_add_two_le hn (fun z hz ↦ ?_)
    hxy hm
  rw [dinf_comm]
  have h := hT y hy z (mem_compl.2 hz)
  have h' := Nat.mul_le_mul_right (C.L ^ n)
    (by omega : 4 * C.L ^ 𝔟.eMc + 2 ≤ 7 * C.L ^ 𝔟.eMc + 3)
  have : 0 < (7 * C.L ^ 𝔟.eMc + 3) * C.L ^ n := by have := C.L_pos; positivity
  omega

end Collar

/-! ### The sequences off the old regions -/

section Sequences

variable {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {x : Site C.size}

/-- A site of `Ω_n` lies in no set `X^{∼-2} = X ∖ Ω_n`. -/
theorem AreSmallOld.forall_notMem_componentInterior_of_mem_Ω (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hx : x ∈ ℓ.Ω n) : ∀ X ∈ 𝒳, x ∉ ℓ.componentInterior X 2 := fun X hX h ↦ by
  rw [← (h𝒳 X hX).unionSites_sdiff_Ω_eq_componentInterior_two] at h
  exact (mem_sdiff.1 h).2 hx

/-- A site of a treated component off `X^{∼-2} = X ∖ Ω_n` lies in `Ω_n`. -/
theorem AreSmallOld.mem_Ω_of_forall_notMem (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hx : ∀ X ∈ 𝒳, x ∉ ℓ.componentInterior X 2) (hxZ : x ∈ ℓ.treatedRegion 𝒳) : x ∈ ℓ.Ω n := by
  obtain ⟨X, hX, hxX⟩ := mem_treatedRegion.1 hxZ
  by_contra h
  exact hx X hX ((h𝒳 X hX).unionSites_sdiff_Ω_eq_componentInterior_two ▸ mem_sdiff.2 ⟨hxX, h⟩)

/-- **Off the sets `X^{∼-2}` the old sequence is the sequence of the label** (Core,
`def:chain-sequences`(i)). -/
theorem AreSmallOld.mem_chainOldΩ_iff_of_forall_notMem (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hx : ∀ X ∈ 𝒳, x ∉ ℓ.componentInterior X 2) (j : ℕ) :
    x ∈ ℓ.chainOldΩ P 𝒳 j ↔ x ∈ ℓ.Ω j := by
  by_cases hxZ : x ∈ ℓ.treatedRegion 𝒳
  · rcases le_or_gt j n with hj | hj
    · have h := ℓ.toDomainSeq.Ω_anti hj (h𝒳.mem_Ω_of_forall_notMem hx hxZ)
      exact iff_of_true (h𝒳.Ω_subset_chainOldΩ j h) h
    · rw [chainOldΩ_of_gt hj, ℓ.Ω_of_lt j hj]
  · exact mem_chainOldΩ_of_notMem_treatedRegion hxZ

/-- Off the sets `X^{∼-2}` a site lies in no set `𝒲_q`, `q ≤ 3`: these lie in `X ∖ Ω_{h+1}`. -/
theorem AreSmallOld.notMem_chainNbhd_of_forall_notMem (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hx : ∀ X ∈ 𝒳, x ∉ ℓ.componentInterior X 2) {q : ℕ} (hq : q ≤ 3) : x ∉ ℓ.chainNbhd P 𝒳 q := by
  intro h
  obtain ⟨X, hX, hxX⟩ := mem_chainNbhd.1 h
  have hh := (h𝒳 X hX).oldOrder_lt
  have hxX' := (h𝒳 X hX).oldNbhd_subset_unionSites le_rfl hh (by omega) hxX
  exact (h𝒳 X hX).notMem_Ω_of_mem_oldNbhd_three (oldNbhd_mono hq hxX) (ℓ.toDomainSeq.Ω_anti hh
    (h𝒳.mem_Ω_of_forall_notMem hx (mem_treatedRegion.2 ⟨X, hX, hxX'⟩)))

/-- **Off the sets `X^{∼-2}` the support `W⁺ ∪ 𝒵` of the third link lies in that of the second one**
(Core, `def:chain-pair`(iv), (v)): in `𝒴 ∩ W⁺`, as a treated component lies there in `Ω_n`. -/
theorem AreSmallOld.mem_chainOuterRegion_inter_of_forall_notMem (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hx : ∀ X ∈ 𝒳, x ∉ ℓ.componentInterior X 2) (hxW : x ∈ ℓ.chainNewSupport 𝒳) :
    x ∈ ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus := by
  refine mem_inter.2 ⟨mem_compl.2 (h𝒳.notMem_chainNbhd_of_forall_notMem hx (by norm_num)),
    (mem_union.1 hxW).elim id fun hxZ ↦ ?_⟩
  obtain ⟨X, hX, -⟩ := mem_treatedRegion.1 hxZ
  exact ℓ.Ω_self_subset_supportPlus (Nat.one_le_of_lt (h𝒳 X hX).oldOrder_lt)
    (h𝒳.mem_Ω_of_forall_notMem hx hxZ)

/-- **Off the sets `X^{∼-2}` the sequence of the second link and that of the label, localised to one
set, have the same domains** (Core, `def:chain-sequences`(iii), `def:chain-pair`(iv), (v)): the old
sequence is there that of the label, and is cut at `𝒲₂` only. -/
theorem AreSmallOld.mem_outerSeqOn_Ω_iff_labelSeqOn_of_forall_notMem (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G) {Y : Finset (Site C.size)}
    (hx : ∀ X ∈ 𝒳, x ∉ ℓ.componentInterior X 2) (j : ℕ) :
    x ∈ (h𝒳.outerSeqOn 𝔟 hL Y).Ω j ↔ x ∈ (ℓ.labelSeqOn 𝔟 Y).Ω j := by
  rcases le_or_gt j n with hj | hj
  · rw [AreSmallOld.outerSeqOn, labelSeqOn, DomainSeq.localisedSeq_Ω_of_le hj,
      DomainSeq.localisedSeq_Ω_of_le hj, mem_inter, mem_inter]
    refine and_congr_left fun _ ↦ ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj₁
    · simp [DomainSeq.Ω_zero]
    rw [h𝒳.chainOuterSeq_Ω hL _ _ hj₁, mem_inter, h𝒳.mem_chainCutΩ_iff hL 𝔟.M₁_le
      𝔟.eMc_add_two_le (.inr (h𝒳.notMem_chainNbhd_of_forall_notMem hx le_rfl)),
      h𝒳.mem_chainOldΩ_iff_of_forall_notMem hx]
    exact and_iff_left (mem_compl.2 (h𝒳.notMem_chainNbhd_of_forall_notMem hx (by norm_num)))
  · rw [AreSmallOld.outerSeqOn, labelSeqOn, DomainSeq.localisedSeq_Ω_of_lt hj,
      DomainSeq.localisedSeq_Ω_of_lt hj]

/-- **At a distance from the complement of `Y` the localisation to `Y` does not change the domains**
(Core, `def:localised-sequence`): at the sites of a set `T` at the distance `(7M_c + 3)a_n` from
it. -/
theorem mem_labelSeqOn_Ω_iff_of_distGE_compl (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G)
    {T Y : Finset (Site C.size)} (hT : DistGE ((7 * C.L ^ 𝔟.eMc + 3) * C.L ^ n) T Yᶜ)
    (hx : x ∈ T) (j : ℕ) : x ∈ (ℓ.labelSeqOn 𝔟 Y).Ω j ↔ x ∈ ℓ.Ω j := by
  rcases le_or_gt j n with hj | hj
  · rw [labelSeqOn, DomainSeq.localisedSeq_Ω_of_le hj, mem_inter]
    exact and_iff_left (mem_minimalDomain_of_distGE_compl (by omega) hT ℓ.ord_le hx (by simp) hj)
  · rw [labelSeqOn, DomainSeq.localisedSeq_Ω_of_lt hj, ℓ.Ω_of_lt j hj]

variable {T Y : Finset (Site C.size)}

/-- The sites of `T` off the sets `X^{∼-2}`, at the distance `(7M_c + 3)a_n` from the
complement of `Y₂`, are in the same layer of the
sequence of the second link on `Y₂` and of the sequence of the label. -/
theorem AreSmallOld.sc_outerSeqOn_eq_label (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
    (𝔟 : BoundaryParams C G) (hT : DistGE ((7 * C.L ^ 𝔟.eMc + 3) * C.L ^ n) T Yᶜ)
    (hxT : x ∈ T)
    (hx : ∀ X ∈ 𝒳, x ∉ ℓ.componentInterior X 2) :
    (h𝒳.outerSeqOn 𝔟 hL Y).toDomSeq.sc x = ℓ.toDomainSeq.toDomSeq.sc x :=
  eq_of_forall_le_iff fun j ↦ by
    rw [← DomSeq.mem_iff, ← DomSeq.mem_iff, DomainSeq.mem_toDomSeq_Ω, DomainSeq.mem_toDomSeq_Ω,
      h𝒳.mem_outerSeqOn_Ω_iff_labelSeqOn_of_forall_notMem hL 𝔟 hx,
      mem_labelSeqOn_Ω_iff_of_distGE_compl hL 𝔟 hT hxT]
    rfl

/-- The sites off the sets `X^{∼-2}` are in the same layer of the old sequence and of the sequence
of the label. -/
theorem AreSmallOld.sc_chainOldSeq_eq_label (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
    (hx : ∀ X ∈ 𝒳, x ∉ ℓ.componentInterior X 2) :
    (h𝒳.chainOldSeq hL).toDomSeq.sc x = ℓ.toDomainSeq.toDomSeq.sc x :=
  eq_of_forall_le_iff fun j ↦ by
    rw [← DomSeq.mem_iff, ← DomSeq.mem_iff, DomainSeq.mem_toDomSeq_Ω, DomainSeq.mem_toDomSeq_Ω]
    exact h𝒳.mem_chainOldΩ_iff_of_forall_notMem hx j

end Sequences

/-! ### The boundary strip of a domain -/

section Strip

/-- **The boundary strip of `Y₁`** (Core, `lem:third-exists`, "the last supremum over sites within
`6M_c a_n` of the complement of `Y₁`"): the sites of `Y₁` at most `6M_c a_n` from a site which is
not in `Y₁`. -/
def boundaryStrip (_ℓ : Label C n) (𝔟 : BoundaryParams C G) (Y₁ : Finset (Site C.size)) : Finset
    (Site C.size) :=
  Y₁ ∩ siteNbhd Y₁ᶜ (6 * C.L ^ 𝔟.eMc * C.L ^ n)

variable (ℓ) in
/-- **The boundary layer of `Y₁`**: the sites of `Y₁` for which the centre of the cell of `T^{(n)}`
is at most `5M_c a_n` from a site which is not in `Y₁`.  If `Y₁` is a union of cells, so is this
set; it lies in the boundary strip, and contains the blocks of the outer bonds of `Y₁`. -/
def boundaryLayer (𝔟 : BoundaryParams C G) (Y₁ : Finset (Site C.size)) : Finset (Site C.size) :=
  {x ∈ Y₁ | (C.cells n ℓ.ord_le).centre ((C.cells n ℓ.ord_le).cubeOf x) ∈
    siteNbhd Y₁ᶜ (5 * C.L ^ 𝔟.eMc * C.L ^ n)}

variable {𝔟 : BoundaryParams C G} {Y₁ : Finset (Site C.size)}

theorem boundaryLayer_subset : ℓ.boundaryLayer 𝔟 Y₁ ⊆ Y₁ := filter_subset _ _

theorem boundaryStrip_subset : ℓ.boundaryStrip 𝔟 Y₁ ⊆ Y₁ := inter_subset_left

theorem isUnion_boundaryLayer (hY : (C.cells n ℓ.ord_le).IsUnion Y₁) :
    (C.cells n ℓ.ord_le).IsUnion (ℓ.boundaryLayer 𝔟 Y₁) := fun x hx y hy ↦ by
  obtain ⟨hxY, hx'⟩ := mem_filter.1 hx
  exact mem_filter.2 ⟨hY x hxY hy, by rwa [CubeGrid.mem_sites.1 hy]⟩

/-- A site is at most `a_n` from the centre of its cell of `T^{(n)}`. -/
private theorem dinf_centre_cubeOf_le_pow (x : Site C.size) :
    dinf x ((C.cells n ℓ.ord_le).centre ((C.cells n ℓ.ord_le).cubeOf x)) ≤ C.L ^ n :=
  ((C.cells n ℓ.ord_le).dinf_centre_cubeOf_le x).trans
    ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))

theorem boundaryLayer_subset_boundaryStrip : ℓ.boundaryLayer 𝔟 Y₁ ⊆ ℓ.boundaryStrip 𝔟 Y₁ := by
  intro x hx
  obtain ⟨hxY, hx'⟩ := mem_filter.1 hx
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx'
  refine mem_inter.2 ⟨hxY, mem_siteNbhd.2 ⟨y, hy, ?_⟩⟩
  have h₁ := dinf_triangle x ((C.cells n ℓ.ord_le).centre ((C.cells n ℓ.ord_le).cubeOf x)) y
  have h₂ := dinf_centre_cubeOf_le_pow (ℓ := ℓ) x
  have h₃ : 1 * C.L ^ n ≤ C.L ^ 𝔟.eMc * C.L ^ n :=
    Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ C.L_pos)
  have h₄ : 6 * C.L ^ 𝔟.eMc * C.L ^ n = 5 * C.L ^ 𝔟.eMc * C.L ^ n + C.L ^ 𝔟.eMc * C.L ^ n := by
    ring
  omega

/-- **The boundary layer lies off the sets `X^{∼-1}`** (Core, the proof of `lem:third-exists`), if
`Y₁` contains the components which it meets: the sites within `M R_n a_n` of `X^{∼-1}` lie in `X`.
-/
theorem notMem_componentInterior_of_mem_boundaryStrip (hL : 28 ≤ C.L)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁)
    {x : Site C.size} (hx : x ∈ ℓ.boundaryStrip 𝔟 Y₁) : x ∉ ℓ.componentInterior X := by
  intro h
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 (mem_inter.1 hx).2
  have h₁ := distGE_componentInterior X 1 x h y
    (mem_compl.2 fun hyX ↦ mem_compl.1 hy (hXY hyX))
  have h₂ := Nat.mul_le_mul_right (C.L ^ n)
    (CubeSystem.six_mul_pow_add_two_le_M hL 𝔟.eMc_add_two_le)
  have h₃ : C.M * C.L ^ n ≤ C.M * C.R n * C.L ^ n :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
  have h₄ := pow_pos C.L_pos n
  rw [add_mul] at h₂
  omega

/-- The boundary strip of a domain `Y₁` which contains the components it meets lies off all the sets
`X^{∼-2}` (Core, the proof of `lem:third-exists`). -/
theorem forall_notMem_componentInterior_of_mem_boundaryStrip (hL : 28 ≤ C.L)
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (hY : ∀ X ∈ 𝒳, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty →
      (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) {x : Site C.size} (hx : x ∈ ℓ.boundaryStrip 𝔟 Y₁) :
    ∀ X ∈ 𝒳, x ∉ ℓ.componentInterior X 2 := fun X hX h ↦ by
  have h₁ := componentInterior_anti X (by norm_num : 1 ≤ 2) h
  exact notMem_componentInterior_of_mem_boundaryStrip hL (hY X hX ⟨x, mem_inter.2
    ⟨componentInterior_subset X h₁, boundaryStrip_subset hx⟩⟩) hx h₁

/-- The boundary strip of the body `𝖻_X` lies outside `X^{∼1}` (Core, `def:wilson-part`): the sites
within `MR_na_n` of `X^{∼1}` lie in `X^{∼2} ⊆ 𝖻_X`. -/
theorem boundaryStrip_bodyDomain_subset (hL : 28 ≤ C.L) {X : Finset (C.pi n ℓ.ord_le).Idx} :
    ℓ.boundaryStrip 𝔟 (ℓ.bodyDomain X 0) ⊆ ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1 := by
  refine fun x hx ↦ mem_sdiff.2 ⟨boundaryStrip_subset hx, fun h ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 (mem_inter.1 hx).2
  have h₁ := (C.r n ℓ.ord_le).distGE_unionSites_enlargeIter
    ((C.r n ℓ.ord_le).meeting ((C.pi n ℓ.ord_le).unionSites X)) 1 1 x h y
    (mem_compl.2 fun hyX ↦ mem_compl.1 hy (CubeGrid.subset_enlargeSites _ _ _ hyX))
  have h₂ := Nat.mul_le_mul_right (C.L ^ n)
    (CubeSystem.six_mul_pow_add_two_le_M hL 𝔟.eMc_add_two_le)
  have h₃ : C.M * C.L ^ n ≤ C.M * C.R n * C.L ^ n :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
  have h₄ := pow_pos C.L_pos n
  rw [add_mul] at h₂
  rw [CubeSystem.r_side] at h₁
  omega

/-- **The blocks of an outer bond of `Y₁` lie in the boundary layer and in `Ω_i`** (Core, the proof
of `lem:third-exists`, `prop:chain-domains`(iii)), for a bond of the layer `i` of the sequence of
the label localised to `Y₁` which is not one of the label, with its blocks in `Y₁`. -/
theorem bondCells_subset_boundaryLayer_of_mem_layerBonds_labelSeqOn (hL : 28 ≤ C.L)
    (hMc : 1 ≤ 𝔟.eMc) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (ℓ.labelSeqOn 𝔟 Y₁).layerBonds i hi) (hbℓ : b ∉ ℓ.toDomainSeq.layerBonds i hi)
    (hbY : C.bondCells hi b ⊆ Y₁) : C.bondCells hi b ⊆ ℓ.boundaryLayer 𝔟 Y₁ ∩ ℓ.Ω i := by
  have hΩ : ℓ.toDomainSeq.Ω (n + 1) = ∅ := ℓ.Ω_of_lt (n + 1) n.lt_succ_self
  obtain ⟨-, y, hy, hyΩ, -⟩ := DomainSeq.exists_end_mem_Ω_succ_of_notMem_layerBonds hΩ hb hbℓ
  refine fun z hz ↦ mem_inter.2 ⟨mem_filter.2 ⟨hbY hz, ?_⟩,
    ℓ.toDomainSeq.bondCells_subset_Ω_of_mem_bondsMeeting (by
      have := C.two_mul_L_le_mul_pow_eM
      omega) hi (Nat.le_succ i) (Scales.mem_bondsMeeting.2 ?_) hz⟩
  · obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 (DomainSeq.bondCells_subset_siteNbhd_of_notMem_layerBonds
      (by omega) 𝔟.M₁_le hΩ hb hbℓ hz)
    refine mem_siteNbhd.2 ⟨w, hw, ?_⟩
    have h₁ := dinf_triangle ((C.cells n ℓ.ord_le).centre ((C.cells n ℓ.ord_le).cubeOf z)) z w
    have h₂ := dinf_centre_cubeOf_le_pow (ℓ := ℓ) z
    rw [dinf_comm] at h₂
    have h₃ : 3 ≤ C.L ^ 𝔟.eMc := (by omega : 3 ≤ C.L).trans
      (Nat.le_self_pow (by omega) _)
    have h₄ := Nat.mul_le_mul_right (C.L ^ n) h₃
    have h₅ : 5 * C.L ^ 𝔟.eMc * C.L ^ n = 4 * C.L ^ 𝔟.eMc * C.L ^ n + C.L ^ 𝔟.eMc * C.L ^ n := by
      ring
    rw [add_mul] at hzw
    omega
  · rcases hy with rfl | rfl
    exacts [.inl hyΩ, .inr hyΩ]

end Strip

end CoreLean.WilsonLoop.Label
