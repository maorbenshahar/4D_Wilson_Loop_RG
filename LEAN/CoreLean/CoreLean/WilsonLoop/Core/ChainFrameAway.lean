module

public import CoreLean.WilsonLoop.Core.ChainSecondBonds
public import CoreLean.WilsonLoop.Core.ChainSecondConfig
public import CoreLean.WilsonLoop.Core.ChainSecondSource
public import CoreLean.WilsonLoop.Core.ComponentInterior

/-!
# The transformations of the three links away from the treated components

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:kept-anchors`(ii), the identity: at a point
`y` of the determining set of the sequence of the label, outside the union `𝒵` of the treated
components and at a distance of at least `M a_n` from the complement of `Y₁`, the transformation of
the third configuration is `k₁(y) = g₃(y)⁻¹ g₂(y)⁻¹ g₁(y)⁻¹`, with the transformations `g_i` of
`lem:collar-flow` of the three links.

The three links have the sequences `firstSetting`, `secondSetting` and `thirdSetting`: localisations
of the new sequence, of the old sequence and of the sequence of the label.  Outside `𝒵` these three
have the same domains, and a localisation changes the domains only within `4M_c a_n` of the
complement of its set and within `4M_c a_h` of `𝒲₂`.  So `y` is its own block for the three links,
and it is no end of a boundary bond.

## Main definitions

* `LocalisedSetting.linkGauge`: the transformation `k = h̄ῡg⁻¹` of `eq:link`, in one setting.  The
  transformations `k₃` and `k₂` of the first two configurations are of this form
  (`Label.AreSmallOld.firstTransform_eq_linkGauge`, `.secondGauge_eq_linkGauge`).
* `Label.stageCells`: the set `𝖣_X` of `prop:third-configuration`.
* `Label.AreSmallOld.thirdTransform`: the transformation `h` of the third link, after
  `eq:third-objects`.
* `Label.AreSmallOld.thirdGauge`: the transformation `k₁` of the third configuration.

## Main statements

* `LocalisedSetting.linkGauge_eq_mul_inv`: `k(y) = h(y)g(y)⁻¹` at a point of the determining set
  which is farther than `(6M_c + 1)a_n` from the complement of the domain.
* `Label.AreSmallOld.linkGauge_firstSetting_eq_mul_inv`, `.linkGauge_outerSetting_eq_mul_inv`: this
  in the settings of the three links, at a point `y` as above.
* `Label.AreSmallOld.firstTransform_eq_inv`, `.secondGauge_eq_mul_inv`, `.thirdGauge_eq_mul_inv`:
  the three links at the point `y`.
* `Label.AreSmallOld.thirdGauge_eq`: the identity of `lem:kept-anchors`(ii).

## Implementation notes

* **The data of the third link.**  `κ₁` (`prop:third-inside`), the transformations `k_X` and the
  cut-offs `χ_X` (`lem:stage-frame`, `prop:third-configuration`) are arguments of `thirdTransform`:
  the identity uses only where they are read.  Of `χ_X` it uses that it vanishes at twice the unit
  from `𝖣_X`, as in the proposition.
* **Weaker hypotheses.**  The Core has `Y₁^∼ ⊂ Y₂` and `Y₂^∼ ⊂ Y₃`; the identity needs only
  `Y₁ ⊆ Y₂ ⊆ Y₃`.

## References

* Core, `lem:kept-anchors`, `prop:third-configuration`, `eq:third-objects`,
  `eq:second-frame-factor`, `lem:chain-link`, `eq:link`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid SmallFieldBlocks

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Two sequences with the same domains at a site -/

section Sequences

variable {S : Scales} {e₁ e₂ : ℕ} {he₁ : e₁ ≤ S.mT} {he₂ : e₂ ≤ S.mT} {R₁ R₂ : ℕ}
  {D₁ : DomainSeq S e₁ he₁ R₁} {D₂ : DomainSeq S e₂ he₂ R₂} {x : Site S.size}

/-- A site which lies in the same domains of two sequences has the same scale in both. -/
theorem DomainSeq.sc_eq_of_mem_Ω_iff (h : ∀ j, x ∈ D₁.Ω j ↔ x ∈ D₂.Ω j) :
    D₁.toDomSeq.sc x = D₂.toDomSeq.sc x :=
  le_antisymm ((D₂.toDomSeq.mem_iff x _).1 ((h _).1 (D₁.toDomSeq.mem_sc x)))
    ((D₁.toDomSeq.mem_iff x _).1 ((h _).2 (D₂.toDomSeq.mem_sc x)))

/-- A site which lies in the same domains of two sequences has the same block centre in both. -/
theorem DomainSeq.bc_eq_of_mem_Ω_iff (h : ∀ j, x ∈ D₁.Ω j ↔ x ∈ D₂.Ω j) :
    bc D₁.toDomSeq x = bc D₂.toDomSeq x := by
  unfold bc
  rw [DomainSeq.sc_eq_of_mem_Ω_iff h]
  rfl

end Sequences

/-! ### The transformation of a link -/

namespace LocalisedSetting

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  (𝔖 : LocalisedSetting he R he' R')

/-- **The transformation `k = h̄ῡg⁻¹` of a link** (Core, `eq:link`): the transformation `h` and the
function `υ` of `lem:chain-link`, both at the points of the determining set of the localised
sequence, and the transformation `g` of `lem:collar-flow`, for the maps `𝒜`, `E`, `υ` and `g` of the
two lemmata at the data `J`. -/
def linkGauge (𝒜 : LinkArgument N S → Form1 N S.size)
    (E : LinkArgument N S → LayerValues (Matrix (Fin N) (Fin N) ℂ) S)
    (υ : LinkArgument N S → Site S.size → GLN) (g : FlowArgument N S → Site S.size → GLN)
    (J : LinkArgument N S) (h : Site S.size → GLN) (x : Site S.size) : GLN :=
  h (bc 𝔖.D'.toDomSeq x) * υ J (bc 𝔖.D'.toDomSeq x) * (g ⟨J.toFlowBase, 𝒜 J, E J⟩ x)⁻¹

variable {𝔖} {n : ℕ} {Y₀ : Finset (Site S.size)} {y : Site S.size}

/-- **A site farther than `(6M_c + 1)a_n` from the complement of the domain is no end of a boundary
bond** (Core, the proof of `lem:kept-anchors`(ii)). -/
theorem centre_ne_of_mem_boundaryBonds (hΩ : 𝔖.D'.Ω (n + 1) = ∅)
    (hy : ∀ z ∉ Y₀, (6 * S.L ^ e' + 1) * S.L ^ n < dinf y z) {i : ℕ} {hi : i ≤ S.k}
    {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ 𝔖.boundaryBonds n Y₀ i hi) :
    (S.cells i hi).centre b.2 ≠ y ∧ (S.cells i hi).centre (b.2 + unit _ b.1) ≠ y := by
  obtain ⟨hb₁, hb₂⟩ := mem_inter.1 hb
  have hin : S.L ^ i ≤ S.L ^ n :=
    Nat.pow_le_pow_right S.L_pos (DomainSeq.le_of_mem_layerBonds hΩ (mem_sdiff.1 hb₁).1)
  have hd : dinf ((S.cells i hi).centre b.2) ((S.cells i hi).centre (b.2 + unit _ b.1)) ≤
      S.L ^ i := (S.cells i hi).dinf_centre_add_unit_le b.2 b.1
  -- a site within `a_n` of a site of `S_∂` is not `y`
  have key {p : Site S.size} (hp : p ∈ 𝔖.boundarySites n Y₀) : ¬ dinf y p ≤ S.L ^ n := fun h ↦ by
    obtain ⟨z, hz, hpz⟩ := mem_siteNbhd.1 (mem_inter.1 hp).2
    have h₁ := hy z (mem_compl.1 hz)
    have h₂ := dinf_triangle y p z
    rw [add_mul, one_mul] at h₁
    omega
  constructor <;> rintro rfl <;> rcases Scales.mem_bondsMeeting.1 hb₂ with h | h
  · exact key h (by simp)
  · exact key h (hd.trans hin)
  · exact key h (by rw [dinf_comm]; exact hd.trans hin)
  · exact key h (by simp)

variable [NeZero N] [NeZero R] [NeZero R'] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {ν : FlowNumbers}

/-- **The transformation of a link away from the boundary of its domain** (Core, the proof of
`lem:kept-anchors`(ii)): `k(y) = h(y)g(y)⁻¹` at a point `y` of the determining set of the localised
sequence which is farther than `(6M_c + 1)a_n` from the complement of the domain `Y°`, since
`υ(y) = 1`. -/
theorem linkGauge_eq_mul_inv {ϑcol ϑf ϑ Cl τ₀ s : ℝ} {U : SupportField G 𝔖.X}
    {Z : MinimiserCentre G S} {χ : Site S.size → ℝ} {𝒜 : LinkArgument N S → Form1 N S.size}
    {E : LinkArgument N S → LayerValues (Matrix (Fin N) (Fin N) ℂ) S}
    {υ : LinkArgument N S → Site S.size → GLN} {g : FlowArgument N S → Site S.size → GLN}
    {J : LinkArgument N S} {h : Site S.size → GLN}
    (hl : 𝔖.IsChainLink n Y₀ hr hG ν ϑcol ϑf ϑ Cl U Z χ τ₀ s J (𝒜 J) (E J) (υ J))
    (hΩ : 𝔖.D'.Ω (n + 1) = ∅) (hyY : y ∈ 𝔖.Y) (hyB : bc 𝔖.D'.toDomSeq y = y)
    (hy : ∀ z ∉ Y₀, (6 * S.L ^ e' + 1) * S.L ^ n < dinf y z) :
    𝔖.linkGauge 𝒜 E υ g J h y = h y * (g ⟨J.toFlowBase, 𝒜 J, E J⟩ y)⁻¹ := by
  have hυ : υ J (bc 𝔖.D'.toDomSeq y) = 1 := hl.factor_eq_one y hyY fun i hi b hb ↦ by
    rw [hyB]
    exact centre_ne_of_mem_boundaryBonds hΩ hy hb
  rw [linkGauge, hυ, hyB, mul_one]

end LocalisedSetting

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-! ### The supports of the cut-offs of the stages -/

variable (ℓ) in
/-- **The set `𝖣_X`** (Core, `prop:third-configuration`): the union of the cells of the points of
the determining set of the label which are ends of bonds of the sets `𝖻(D_j)`, `j < n`.  The sets
`D_j` are empty for `j < h`. -/
def stageCells (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) : Finset (Site C.size) :=
  open Classical in
  univ.filter fun x ↦ ∃ (j : ℕ) (hj : j < n), ∃ b ∈ ℓ.stageFineBonds P X j hj,
    bc ℓ.toDomainSeq.toDomSeq x = (C.cells j (hj.trans_le ℓ.ord_le).le).centre b.2 ∨
      bc ℓ.toDomainSeq.toDomSeq x =
        (C.cells j (hj.trans_le ℓ.ord_le).le).centre (b.2 + unit _ b.1)

/-- The units of the label are at most `a_n`. -/
theorem sc_toDomainSeq_le (x : Site C.size) : ℓ.toDomainSeq.toDomSeq.sc x ≤ n :=
  DomainSeq.sc_le_of_notMem (by
    change x ∉ ℓ.Ω (n + 1)
    rw [ℓ.Ω_of_lt _ n.lt_succ_self]
    exact notMem_empty x)

/-- **The sites near the sets `D_j` of the stages lie in the component** (Core, the proofs of
`prop:third-configuration` and `lem:kept-anchors`): a site within `4a_n` of `𝖣_X` lies in `X`, the
sets `D_j` lying in `X^{∼-2}`. -/
theorem IsSmallOld.mem_unionSites_of_dinf_stageCells_le_four_mul
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) {x z : Site C.size}
    (hz : z ∈ ℓ.stageCells P.toOperationParams X) (hxz : dinf x z ≤ 4 * C.L ^ n) :
    x ∈ (C.pi n ℓ.ord_le).unionSites X := by
  classical
  obtain ⟨j, hj, b, hb, hbz⟩ := (mem_filter.1 hz).2
  have hjn : C.L ^ j ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hj.le
  have hzn : C.L ^ ℓ.toDomainSeq.toDomSeq.sc z ≤ C.L ^ n :=
    Nat.pow_le_pow_right C.L_pos (sc_toDomainSeq_le z)
  have hz' : dinf z (bc ℓ.toDomainSeq.toDomSeq z) < C.L ^ ℓ.toDomainSeq.toDomSeq.sc z :=
    dinf_bc_lt _ z
  have hd : dinf ((C.cells j (hj.trans_le ℓ.ord_le).le).centre b.2)
      ((C.cells j (hj.trans_le ℓ.ord_le).le).centre (b.2 + unit _ b.1)) ≤ C.L ^ j :=
    (C.cells j (hj.trans_le ℓ.ord_le).le).dinf_centre_add_unit_le b.2 b.1
  -- an end of the bond lies in `D_j`, within `a_j` of the point of the determining set
  obtain ⟨p, hp, hzp⟩ : ∃ p ∈ ℓ.stageDomain P.toOperationParams X j,
      dinf (bc ℓ.toDomainSeq.toDomSeq z) p ≤ C.L ^ j := by
    have hd' := hd
    rw [dinf_comm] at hd'
    rcases Scales.mem_bondsMeeting.1 (mem_sdiff.1 hb).1 with h | h <;> refine ⟨_, h, ?_⟩ <;>
      rcases hbz with e | e <;> rw [e]
    exacts [by simp, hd', hd, by simp]
  obtain ⟨hpX, hpΩ⟩ := mem_inter.1 hp
  have h₁ := dinf_triangle x z p
  have h₂ := dinf_triangle z (bc ℓ.toDomainSeq.toDomSeq z) p
  have h₃ : 2 * C.L ^ 1 * C.L ^ n ≤ C.M * C.R n * C.L ^ n :=
    C.two_mul_pow_mul_pow_le_M_mul_R_mul_pow (by have := C.eM₂_add_two_le; omega) n n
  have h₃' : 6 * C.L ^ n ≤ 2 * C.L ^ 1 * C.L ^ n :=
    Nat.mul_le_mul_right _ (by have := C.three_le_L; rw [pow_one]; omega)
  refine componentInterior_subset (d := 1) X (mem_componentInterior_of_dinf_le (d := 1)
    (hX.unionSites_sdiff_Ω_subset_componentInterior_two hj
      (mem_sdiff.2 ⟨hpX, (mem_sdiff.1 hpΩ).2⟩)) ?_)
  rw [dinf_comm]
  omega

/-- **The supports of the functions `χ_X` lie in the component** (Core, the proofs of
`prop:third-configuration` and `lem:kept-anchors`): a site within twice the unit of the label of
`𝖣_X` lies in `X`. -/
theorem IsSmallOld.mem_unionSites_of_dinf_stageCells_le {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) {x z : Site C.size}
    (hz : z ∈ ℓ.stageCells P.toOperationParams X)
    (hxz : dinf x z ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc z) :
    x ∈ (C.pi n ℓ.ord_le).unionSites X :=
  hX.mem_unionSites_of_dinf_stageCells_le_four_mul hz (hxz.trans (Nat.mul_le_mul (by norm_num)
    (Nat.pow_le_pow_right C.L_pos (sc_toDomainSeq_le z))))

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L)

/-! ### The sequences of the links away from the treated components -/

include h𝒳 in
/-- **A site outside `𝒵` is farther than `9M_c a_h` from `𝒲₂`** (Core, the proof of
`lem:kept-anchors`(ii)). -/
theorem lt_dinf_chainNbhd_of_notMem_treatedRegion {eMc : ℕ} (heMc : eMc + 2 ≤ C.eM)
    {y w : Site C.size} (hy : y ∉ ℓ.treatedRegion 𝒳)
    (hw : w ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2) :
    9 * C.L ^ eMc * C.L ^ P.oldOrder n < dinf w y := by
  have h₁ := h𝒳.distGE_chainNbhd_two_compl_chainReducedRegion w hw y (mem_compl.2 fun h ↦ hy
    (h𝒳.treatedBoxRegion_subset_treatedRegion (h𝒳.chainReducedRegion_subset_treatedBoxRegion h)))
  have h₂ : 9 * C.L ^ eMc * C.L ^ P.oldOrder n ≤ C.M * C.L ^ n := by
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right C.L_pos (P.oldOrder_le n))
    calc 9 * C.L ^ eMc ≤ C.L ^ 2 * C.L ^ eMc :=
          Nat.mul_le_mul_right _ (by have := C.three_le_L; nlinarith)
      _ = C.L ^ (eMc + 2) := by ring
      _ ≤ C.M := Nat.pow_le_pow_right C.L_pos heMc
  have h₃ : 0 < C.M * C.L ^ n := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  omega

variable {h𝒳 hL} {G : GaugeGroup N} {𝔟 : BoundaryParams C G} {x : Site C.size}

/-- **The localisation of the first link changes the new sequence only next to the complement of its
domain**: at a site farther than `4M_c a_n` from it the domains are the same. -/
theorem mem_firstSetting_Ω_iff {Y₀ : Finset (Site C.size)}
    (hY : ∀ z ∉ Y₀, 4 * C.L ^ 𝔟.eMc * C.L ^ n < dinf z x) (j : ℕ) :
    x ∈ (h𝒳.firstSetting 𝔟 hL Y₀).D'.Ω j ↔ x ∈ (h𝒳.chainNewSeq hL).Ω j := by
  rw [firstSetting_D', newSeqOn]
  rcases le_or_gt j n with hj | hj
  · rw [DomainSeq.localisedSeq_Ω_of_le hj, mem_inter, and_iff_left_iff_imp]
    intro _
    by_contra hx
    obtain ⟨z, hz, hzx⟩ := exists_dinf_le_four_mul_of_notMem_minimalDomain (by omega) 𝔟.M₁_le hj
      (by have := 𝔟.heMc; have := ℓ.ord_le; omega) hx
    exact absurd hzx (hY z (mem_compl.1 hz)).not_ge
  · rw [DomainSeq.localisedSeq_Ω_of_lt hj, subset_empty.1
      (((h𝒳.chainNewSeq hL).Ω_anti (Nat.succ_le_of_lt hj)).trans_eq chainNewSeq_Ω_succ)]

/-- **The refinement of the second and of the third link changes the given sequence only next to the
complement of its domain and next to `𝒲₂`**: at a site farther than `4M_c a_n` from the first and
`4M_c a_h` from the second the domains are the same. -/
theorem mem_outerSetting_Ω_iff {D : DomainSeq C.toScales C.eM C.eM_le_mT 27}
    {hD : ∀ i, D.Ω i ⊆ ℓ.chainOldΩ P.toOperationParams 𝒳 i} {Y₀ : Finset (Site C.size)}
    (hY : ∀ z ∉ Y₀, 4 * C.L ^ 𝔟.eMc * C.L ^ n < dinf z x)
    (hW : ∀ w ∈ ℓ.chainNbhd P.toOperationParams 𝒳 2,
      4 * C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n < dinf w x) (j : ℕ) :
    x ∈ (h𝒳.outerSetting 𝔟 hL D hD Y₀).D'.Ω j ↔ x ∈ D.Ω j := by
  have hk := ℓ.ord_le
  have hmT := 𝔟.heMc
  have hhn := P.oldOrder_le n
  refine ⟨fun h ↦ (h𝒳.outerSetting 𝔟 hL D hD Y₀).Ω_subset j h, fun hx ↦ ?_⟩
  have hj : j ≤ n := by
    by_contra! hj
    exact notMem_empty x (chainOldΩ_of_gt (ℓ := ℓ) (P := P.toOperationParams) hj ▸ hD j hx)
  rw [outerSetting, DomainSeq.holeSetting_D', DomainSeq.localisedSeq_Ω_of_le hj, mem_inter,
    DomainSeq.cutSeq_Ω]
  refine ⟨?_, ?_⟩
  · rcases le_or_gt j (P.oldOrder n) with hjh | hjh
    · rw [cutΩ_of_le hjh]
      refine mem_inter.2 ⟨hx, mem_union_left _ ?_⟩
      by_contra h
      obtain ⟨w, hw, hwx⟩ := exists_dinf_le_four_mul_of_notMem_minimalDomain (by omega) 𝔟.M₁_le hjh
        (by omega) h
      exact absurd hwx (hW w (by simpa using hw)).not_ge
    · rwa [cutΩ_of_gt hjh]
  · by_contra h
    obtain ⟨z, hz, hzx⟩ := exists_dinf_le_four_mul_of_notMem_minimalDomain (by omega) 𝔟.M₁_le hj
      (by omega) h
    exact absurd hzx (hY z (mem_compl.1 hz)).not_ge

/-- The localised sequence of the first link has the order `n`. -/
theorem firstSetting_Ω_succ (Y₀ : Finset (Site C.size)) :
    (h𝒳.firstSetting 𝔟 hL Y₀).D'.Ω (n + 1) = ∅ := by
  rw [firstSetting_D', newSeqOn, DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self]

/-- The refinements of the second and of the third link have the order `n`. -/
theorem outerSetting_Ω_succ {D : DomainSeq C.toScales C.eM C.eM_le_mT 27}
    {hD : ∀ i, D.Ω i ⊆ ℓ.chainOldΩ P.toOperationParams 𝒳 i} (Y₀ : Finset (Site C.size)) :
    (h𝒳.outerSetting 𝔟 hL D hD Y₀).D'.Ω (n + 1) = ∅ := by
  rw [outerSetting, DomainSeq.holeSetting_D', DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self]

/-- **Outside `𝒵` the new sequence is the sequence of the label** (Core, the proof of
`lem:kept-anchors`(ii)). -/
theorem mem_chainNewSeq_Ω_iff_of_notMem_treatedRegion (hx : x ∉ ℓ.treatedRegion 𝒳) (j : ℕ) :
    x ∈ (h𝒳.chainNewSeq hL).Ω j ↔ x ∈ ℓ.toDomainSeq.Ω j := by
  rw [chainNewSeq_Ω, chainNewΩ]
  split_ifs with hj
  · rw [chainOldΩ_union_treatedRegion, mem_union, or_iff_left hx]
    rfl
  · change _ ↔ x ∈ ℓ.Ω j
    rw [ℓ.Ω_of_lt j (not_le.1 hj)]

/-! ### The transformations of the third link -/

section Third

variable (h𝒳 hL)

open Classical in
/-- **The transformation `h` of the third link** (Core, the proof of `prop:third-configuration`,
after `eq:third-objects`): `κ₁(y)v(y)` within the distance `9M_c a_h` of `𝒲₂`, the transformation
`k_X(y)` of `lem:stage-frame` in the support of the cut-off `χ_X` of a component `X`, and `k₂(y₀)`
otherwise, for the point `y₀` of the determining set of the old sequence whose block contains `y`.
The functions `χ_X` of the components which do not lie in `Y₁` are `0`. -/
def thirdTransform (eMc : ℕ) (κ₁ v : Site C.size → GLN)
    (χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ)
    (kX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → GLN) (k₂ : Site C.size → GLN)
    (y : Site C.size) : GLN :=
  if y ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (9 * C.L ^ eMc * C.L ^ P.oldOrder n) then
    κ₁ y * v y
  else if hX : ∃ X ∈ 𝒳, χ X y ≠ 0 then kX hX.choose y
  else k₂ (bc (h𝒳.chainOldSeq hL).toDomSeq y)

variable [CompactSpace G.carrier] (𝔫 : StageNumbers C G)

/-- **The transformation `k₁ = h̄ῡg₁⁻¹` of the third configuration** (Core,
`prop:third-configuration`, `eq:link`), for the maps `𝒜`, `E`, `υ` of `lem:chain-link` and `g` of
`lem:collar-flow` in the setting of the third link, at its data `J` and its transformation `h`
(`thirdTransform`). -/
def thirdGauge (Y₁ : Finset (C.pi n ℓ.ord_le).Idx)
    (𝒜 : LinkArgument N C.toScales → Form1 N C.size)
    (E : LinkArgument N C.toScales → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales)
    (υ : LinkArgument N C.toScales → Site C.size → GLN)
    (g : FlowArgument N C.toScales → Site C.size → GLN) (J : LinkArgument N C.toScales)
    (h : Site C.size → GLN) : Site C.size → GLN :=
  (h𝒳.thirdSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₁)).linkGauge 𝒜 E υ g J h

end Third

/-! ### The three links at a point away from the treated components -/

section Away

variable [CompactSpace G.carrier] {𝔫 : StageNumbers C G} {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx}
  {y : Site C.size}

omit [CompactSpace G.carrier] in
/-- **A point of the determining set of the label is one of that of the first link** (Core, the
proof of `lem:kept-anchors`(ii)), if it lies outside `𝒵` and is farther than `4M_c a_n` from the
complement of the domain. -/
theorem bc_firstSetting_eq_self {Y₀ : Finset (Site C.size)}
    (hyB : y ∈ detB ℓ.toDomainSeq.toDomSeq) (hyZ : y ∉ ℓ.treatedRegion 𝒳)
    (hY : ∀ z ∉ Y₀, 4 * C.L ^ 𝔟.eMc * C.L ^ n < dinf z y) :
    bc (h𝒳.firstSetting 𝔟 hL Y₀).D'.toDomSeq y = y :=
  (DomainSeq.bc_eq_of_mem_Ω_iff fun j ↦ (mem_firstSetting_Ω_iff hY j).trans
    (mem_chainNewSeq_Ω_iff_of_notMem_treatedRegion hyZ j)).trans ((mem_detB_iff_bc_eq _ y).1 hyB)

omit [CompactSpace G.carrier] in
/-- The same for the second and the third link, whose given sequence agrees with that of the label
at the point. -/
theorem bc_outerSetting_eq_self {D : DomainSeq C.toScales C.eM C.eM_le_mT 27}
    {hD : ∀ i, D.Ω i ⊆ ℓ.chainOldΩ P.toOperationParams 𝒳 i} {Y₀ : Finset (Site C.size)}
    (hyD : ∀ j, y ∈ D.Ω j ↔ y ∈ ℓ.toDomainSeq.Ω j)
    (hyB : y ∈ detB ℓ.toDomainSeq.toDomSeq) (hyZ : y ∉ ℓ.treatedRegion 𝒳)
    (hY : ∀ z ∉ Y₀, 4 * C.L ^ 𝔟.eMc * C.L ^ n < dinf z y) :
    bc (h𝒳.outerSetting 𝔟 hL D hD Y₀).D'.toDomSeq y = y := by
  refine (DomainSeq.bc_eq_of_mem_Ω_iff fun j ↦ (mem_outerSetting_Ω_iff hY (fun w hw ↦ ?_) j).trans
    (hyD j)).trans ((mem_detB_iff_bc_eq _ y).1 hyB)
  exact lt_of_le_of_lt (by gcongr; norm_num)
    (h𝒳.lt_dinf_chainNbhd_of_notMem_treatedRegion 𝔟.eMc_add_two_le hyZ hw)

omit [CompactSpace G.carrier] in
/-- A distance of at least `M a_n` is greater than `(6M_c + 1)a_n`. -/
theorem _root_.CoreLean.WilsonLoop.BoundaryParams.six_mul_add_one_mul_lt_of_pi_side_le
    (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) {hn : n ≤ C.k} {d : ℕ} (hd : (C.pi n hn).side ≤ d) :
    (6 * C.L ^ 𝔟.eMc + 1) * C.L ^ n < d := by
  have h₁ := (𝔟.sq_mul_le_pi_side hL hn).trans hd
  have h₂ : 0 < C.L ^ n := pow_pos C.L_pos _
  have h₃ : C.L ^ n ≤ C.L ^ 𝔟.eMc * C.L ^ n := Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
  rw [mul_assoc] at h₁
  rw [add_mul, one_mul, mul_assoc]
  omega

omit [CompactSpace G.carrier] in
/-- A distance of at least `M a_n` from the complement of a union of cubes is greater than
`4M_c a_n`, the width of the boundary layer of a localised sequence. -/
theorem four_mul_lt_dinf_of_pi_side_le (hL : 28 ≤ C.L) {Y : Finset (C.pi n ℓ.ord_le).Idx}
    (hyY : ∀ z ∉ (C.pi n ℓ.ord_le).unionSites Y, (C.pi n ℓ.ord_le).side ≤ dinf y z)
    (𝔟 : BoundaryParams C G) :
    ∀ z ∉ (C.pi n ℓ.ord_le).unionSites Y, 4 * C.L ^ 𝔟.eMc * C.L ^ n < dinf z y := fun z hz ↦ by
  rw [dinf_comm]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega))
    (𝔟.six_mul_add_one_mul_lt_of_pi_side_le hL (hyY z hz))

omit [CompactSpace G.carrier] in
/-- A site at a distance of at least `M a_n` from the complement of a union of cubes lies in it. -/
theorem mem_unionSites_of_pi_side_le {Y : Finset (C.pi n ℓ.ord_le).Idx}
    (hyY : ∀ z ∉ (C.pi n ℓ.ord_le).unionSites Y, (C.pi n ℓ.ord_le).side ≤ dinf y z) :
    y ∈ (C.pi n ℓ.ord_le).unionSites Y := by
  by_contra h
  have h₁ := hyY y h
  have h₂ := (C.pi n ℓ.ord_le).side_pos
  rw [dinf_self] at h₁
  omega

section First

variable [NeZero N] {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
  {𝒜 : LinkArgument N C.toScales → Form1 N C.size}
  {E : LinkArgument N C.toScales → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
  {υ : LinkArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {g : FlowArgument N C.toScales → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

omit [NeZero N] in
/-- The transformation `k₃` is the transformation of the first link for `h = hd⁻¹`. -/
theorem firstTransform_eq_linkGauge (B : FlowBase N C.toScales) (𝔄 H₃ : Form1 N C.size) :
    h𝒳.firstTransform hL 𝔫 R s Y₃ z 𝒜 E υ g B 𝔄 H₃ =
      (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).linkGauge 𝒜 E υ g
        (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 H₃)
        (ℓ.boxTransform P 𝒳 𝔫 R s z (expMul (C.spacing 0 : ℂ) 𝔄 B.config)) :=
  rfl

omit [NeZero N] [CompactSpace G.carrier] in
/-- The transformation `k₂` is the transformation of the second link. -/
theorem secondGauge_eq_linkGauge (J : LinkArgument N C.toScales) (h : Site C.size → GLN) :
    h𝒳.secondGauge hL 𝔫 Y₂ 𝒜 E υ g J h =
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).linkGauge 𝒜 E υ g
        J h :=
  rfl

variable {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {ν : FlowNumbers}
  {ϑcol ϑf ϑ Cl τ₀ s' : ℝ} {Zr : MinimiserCentre G C.toScales} {χ' : Site C.size → ℝ}

/-- **The transformation of a link in the setting of the first link, away from the treated
components** (Core, the proof of `lem:kept-anchors`(ii)): `k(y) = h(y)g(y)⁻¹` for every
transformation `h`. -/
theorem linkGauge_firstSetting_eq_mul_inv {J : LinkArgument N C.toScales} {h : Site C.size → GLN}
    {U : SupportField G
      (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).X}
    (hl : (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).IsChainLink n
      ((C.pi n ℓ.ord_le).unionSites Y₃) hr hG ν ϑcol ϑf ϑ Cl U Zr χ' τ₀ s' J (𝒜 J) (E J) (υ J))
    (hyB : y ∈ detB ℓ.toDomainSeq.toDomSeq) (hyZ : y ∉ ℓ.treatedRegion 𝒳)
    (hyY : ∀ z ∉ (C.pi n ℓ.ord_le).unionSites Y₃, (C.pi n ℓ.ord_le).side ≤ dinf y z) :
    (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).linkGauge 𝒜 E υ g J h
      y = h y * (g ⟨J.toFlowBase, 𝒜 J, E J⟩ y)⁻¹ :=
  LocalisedSetting.linkGauge_eq_mul_inv hl
    (firstSetting_Ω_succ _) (mem_unionSites_of_pi_side_le (ℓ := ℓ) hyY)
    (bc_firstSetting_eq_self hyB hyZ (four_mul_lt_dinf_of_pi_side_le (ℓ := ℓ) hL hyY _))
    fun z hz ↦ 𝔫.toBoundaryParams.six_mul_add_one_mul_lt_of_pi_side_le hL (hyY z hz)

/-- **The transformation of a link in the settings of the second and of the third link, away from
the treated components** (Core, the proof of `lem:kept-anchors`(ii)): `k(y) = h(y)g(y)⁻¹` for every
transformation `h`, if the given sequence agrees with that of the label at `y`. -/
theorem linkGauge_outerSetting_eq_mul_inv {D : DomainSeq C.toScales C.eM C.eM_le_mT 27}
    {hD : ∀ i, D.Ω i ⊆ ℓ.chainOldΩ P.toOperationParams 𝒳 i}
    (hyD : ∀ j, y ∈ D.Ω j ↔ y ∈ ℓ.toDomainSeq.Ω j) {J : LinkArgument N C.toScales}
    {h : Site C.size → GLN}
    {U : SupportField G
      (h𝒳.outerSetting 𝔫.toBoundaryParams hL D hD ((C.pi n ℓ.ord_le).unionSites Y₂)).X}
    (hl : (h𝒳.outerSetting 𝔫.toBoundaryParams hL D hD
      ((C.pi n ℓ.ord_le).unionSites Y₂)).IsChainLink n
      ((C.pi n ℓ.ord_le).unionSites Y₂) hr hG ν ϑcol ϑf ϑ Cl U Zr χ' τ₀ s' J (𝒜 J) (E J) (υ J))
    (hyB : y ∈ detB ℓ.toDomainSeq.toDomSeq) (hyZ : y ∉ ℓ.treatedRegion 𝒳)
    (hyY : ∀ z ∉ (C.pi n ℓ.ord_le).unionSites Y₂, (C.pi n ℓ.ord_le).side ≤ dinf y z) :
    (h𝒳.outerSetting 𝔫.toBoundaryParams hL D hD ((C.pi n ℓ.ord_le).unionSites Y₂)).linkGauge 𝒜 E υ g
      J h y = h y * (g ⟨J.toFlowBase, 𝒜 J, E J⟩ y)⁻¹ := by
  have hyW : y ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2 := fun h ↦ by
    simpa using h𝒳.lt_dinf_chainNbhd_of_notMem_treatedRegion 𝔫.toBoundaryParams.eMc_add_two_le hyZ h
  exact LocalisedSetting.linkGauge_eq_mul_inv hl (outerSetting_Ω_succ _)
    (mem_sdiff.2 ⟨mem_unionSites_of_pi_side_le (ℓ := ℓ) hyY, hyW⟩)
    (bc_outerSetting_eq_self hyD hyB hyZ (four_mul_lt_dinf_of_pi_side_le (ℓ := ℓ) hL hyY _))
    fun z hz ↦ 𝔫.toBoundaryParams.six_mul_add_one_mul_lt_of_pi_side_le hL (hyY z hz)

/-- **The first link away from the treated components** (Core, the proof of `lem:kept-anchors`(ii)):
`k₃(y) = g₃(y)⁻¹`. -/
theorem firstTransform_eq_inv {B : FlowBase N C.toScales} {𝔄 H₃ : Form1 N C.size}
    {U : SupportField G
      (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).X}
    (hl : (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).IsChainLink n
      ((C.pi n ℓ.ord_le).unionSites Y₃) hr hG ν ϑcol ϑf ϑ Cl U Zr χ' τ₀ s'
        (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 H₃) (𝒜 (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 H₃))
          (E (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 H₃)) (υ (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 H₃)))
    (hyB : y ∈ detB ℓ.toDomainSeq.toDomSeq) (hyZ : y ∉ ℓ.treatedRegion 𝒳)
    (hyY : ∀ z ∉ (C.pi n ℓ.ord_le).unionSites Y₃, (C.pi n ℓ.ord_le).side ≤ dinf y z) :
    h𝒳.firstTransform hL 𝔫 R s Y₃ z 𝒜 E υ g B 𝔄 H₃ y =
      (g (ℓ.firstFlowArgument P 𝒳 𝔫 R s z 𝒜 E B 𝔄 H₃) y)⁻¹ := by
  rw [firstTransform_eq_linkGauge, linkGauge_firstSetting_eq_mul_inv hl hyB hyZ hyY, boxTransform,
    glueTransform_of_notMem (ℓ := ℓ) fun X hX h ↦
      hyZ (mem_treatedRegion.2 ⟨X, hX, h⟩), one_mul]
  rfl

/-- **The second link away from the treated components** (Core, the proof of
`lem:kept-anchors`(ii)): `k₂(y) = k₃(y)g₂(y)⁻¹`, as `u₀[𝐔](y) = 1`. -/
theorem secondGauge_eq_mul_inv {v k₃ : Site C.size → GLN} {A : ℓ.ChainArguments N}
    {J : LinkArgument N C.toScales}
    {U : SupportField G
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).X}
    (hl : (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).IsChainLink n
      ((C.pi n ℓ.ord_le).unionSites Y₂) hr hG ν ϑcol ϑf ϑ Cl U Zr χ' τ₀ s' J (𝒜 J) (E J) (υ J))
    (hyB : y ∈ detB ℓ.toDomainSeq.toDomSeq) (hyZ : y ∉ ℓ.treatedRegion 𝒳)
    (hyY : ∀ z ∉ (C.pi n ℓ.ord_le).unionSites Y₂, (C.pi n ℓ.ord_le).side ≤ dinf y z) :
    h𝒳.secondGauge hL 𝔫 Y₂ 𝒜 E υ g J (ℓ.secondPairTransform P 𝒳 𝔫 R s z v A k₃) y =
      k₃ y * (g ⟨J.toFlowBase, 𝒜 J, E J⟩ y)⁻¹ := by
  have hyR : y ∉ ℓ.chainReducedRegion P.toOperationParams 𝒳 := fun h ↦ hyZ
    (h𝒳.treatedBoxRegion_subset_treatedRegion (h𝒳.chainReducedRegion_subset_treatedBoxRegion h))
  refine (linkGauge_outerSetting_eq_mul_inv
    (fun j ↦ mem_chainOldΩ_of_notMem_treatedRegion hyZ) hl hyB hyZ hyY).trans ?_
  rw [secondPairTransform, secondTransform, ite_eq_right hyR, referenceTransform,
    glueTransform_of_notMem (ℓ := ℓ) fun X hX h ↦ hyZ (mem_treatedRegion.2 ⟨X, hX, h⟩), one_mul]

/-- **The third link away from the treated components** (Core, the proof of
`lem:kept-anchors`(ii)): `k₁(y) = k₂(y)g₁(y)⁻¹`. -/
theorem thirdGauge_eq_mul_inv {κ₁ v k₂ : Site C.size → GLN}
    {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
    {kX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → GLN}
    (hχ : ∀ X ∈ 𝒳, ∀ x, χ X x ≠ 0 → ∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf x z ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc z)
    {J : LinkArgument N C.toScales}
    {U : SupportField G
      (h𝒳.thirdSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₁)).X}
    (hl : (h𝒳.thirdSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₁)).IsChainLink n
      ((C.pi n ℓ.ord_le).unionSites Y₁) hr hG ν ϑcol ϑf ϑ Cl U Zr χ' τ₀ s' J (𝒜 J) (E J) (υ J))
    (hyB : y ∈ detB ℓ.toDomainSeq.toDomSeq) (hyZ : y ∉ ℓ.treatedRegion 𝒳)
    (hyY : ∀ z ∉ (C.pi n ℓ.ord_le).unionSites Y₁, (C.pi n ℓ.ord_le).side ≤ dinf y z) :
    h𝒳.thirdGauge hL 𝔫 Y₁ 𝒜 E υ g J
        (h𝒳.thirdTransform hL 𝔫.toBoundaryParams.eMc κ₁ v χ kX k₂) y =
      k₂ y * (g ⟨J.toFlowBase, 𝒜 J, E J⟩ y)⁻¹ := by
  have hd := fun w hw ↦ h𝒳.lt_dinf_chainNbhd_of_notMem_treatedRegion (w := w)
    𝔫.toBoundaryParams.eMc_add_two_le hyZ hw
  have hyN : y ∉ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
      (9 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n) := fun h ↦ by
    obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1 h
    have := hd w hw
    rw [dinf_comm] at this
    omega
  have hyχ : ¬ ∃ X ∈ 𝒳, χ X y ≠ 0 := fun ⟨X, hX, h⟩ ↦ by
    obtain ⟨z, hz, hyz⟩ := hχ X hX y h
    exact hyZ (mem_treatedRegion.2
      ⟨X, hX, (h𝒳 X hX).mem_unionSites_of_dinf_stageCells_le hz hyz⟩)
  have hy₀ : bc (h𝒳.chainOldSeq hL).toDomSeq y = y :=
    (DomainSeq.bc_eq_of_mem_Ω_iff fun j ↦ mem_chainOldΩ_of_notMem_treatedRegion hyZ).trans
      ((mem_detB_iff_bc_eq _ y).1 hyB)
  refine (linkGauge_outerSetting_eq_mul_inv (fun _ ↦ Iff.rfl) hl hyB hyZ hyY).trans ?_
  rw [thirdTransform, ite_eq_right hyN, dite_eq_right hyχ, hy₀]

end First

/-- **`lem:kept-anchors`(ii), the identity** (Core): `k₁(y) = g₃(y)⁻¹ g₂(y)⁻¹ g₁(y)⁻¹` at a point
`y` of the determining set of the sequence of the label, outside the union `𝒵` of the components of
`𝒳` and at an `ℓ^∞`-distance of at least `M a_n` from the complement of `Y₁`.  Here `k₃`, `k₂` and
`k₁` are the transformations of the three configurations, each formed with the one before it, for
the maps `𝒜_i`, `E_i`, `υ_i` of `lem:chain-link` and `g_i` of `lem:collar-flow` in the settings of
the three links, at the data `J₃ = firstLinkArgument`, `J₂` and `J₁`. -/
theorem thirdGauge_eq [NeZero N] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {ν : FlowNumbers} {ϑcol ϑf ϑ Cl τ₁ τ₂ τ₃ s₁ s₂ s₃ s : ℝ}
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    {𝒜₁ 𝒜₂ 𝒜₃ : LinkArgument N C.toScales → Form1 N C.size}
    {E₁ E₂ E₃ : LinkArgument N C.toScales → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
    {υ₁ υ₂ υ₃ : LinkArgument N C.toScales → Site C.size → GLN}
    {g₁ g₂ g₃ : FlowArgument N C.toScales → Site C.size → GLN}
    {Z₁ Z₂ Z₃ : MinimiserCentre G C.toScales} {χ₁ χ₂ χ₃ : Site C.size → ℝ}
    {B : FlowBase N C.toScales} {𝔄 H₃ : Form1 N C.size} {A : ℓ.ChainArguments N}
    {J₁ J₂ : LinkArgument N C.toScales} {v κ₁ k₂ k₃ : Site C.size → GLN}
    {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
    {kX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → GLN}
    {U₁ : SupportField G
      (h𝒳.thirdSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₁)).X}
    {U₂ : SupportField G
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).X}
    {U₃ : SupportField G
      (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).X}
    (hY₁₂ : (C.pi n ℓ.ord_le).unionSites Y₁ ⊆ (C.pi n ℓ.ord_le).unionSites Y₂)
    (hY₂₃ : (C.pi n ℓ.ord_le).unionSites Y₂ ⊆ (C.pi n ℓ.ord_le).unionSites Y₃)
    (hl₃ : (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).IsChainLink n
      ((C.pi n ℓ.ord_le).unionSites Y₃) hr hG ν ϑcol ϑf ϑ Cl U₃ Z₃ χ₃ τ₃ s₃
        (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 H₃) (𝒜₃ (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 H₃))
          (E₃ (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 H₃))
            (υ₃ (ℓ.firstLinkArgument P 𝒳 𝔫 R s z B 𝔄 H₃)))
    (hk₃ : k₃ = h𝒳.firstTransform hL 𝔫 R s Y₃ z 𝒜₃ E₃ υ₃ g₃ B 𝔄 H₃)
    (hl₂ : (h𝒳.secondSetting 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y₂)).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₂) hr hG ν
        ϑcol ϑf ϑ Cl U₂ Z₂ χ₂ τ₂ s₂ J₂ (𝒜₂ J₂) (E₂ J₂) (υ₂ J₂))
    (hk₂ : k₂ = h𝒳.secondGauge hL 𝔫 Y₂ 𝒜₂ E₂ υ₂ g₂ J₂ (ℓ.secondPairTransform P 𝒳 𝔫 R s z v A k₃))
    (hχ : ∀ X ∈ 𝒳, ∀ x, χ X x ≠ 0 → ∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf x z ≤ 2 * C.L ^ ℓ.toDomainSeq.toDomSeq.sc z)
    (hl₁ : (h𝒳.thirdSetting 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y₁)).IsChainLink n ((C.pi n ℓ.ord_le).unionSites Y₁) hr hG ν
        ϑcol ϑf ϑ Cl U₁ Z₁ χ₁ τ₁ s₁ J₁ (𝒜₁ J₁) (E₁ J₁) (υ₁ J₁))
    (hyB : y ∈ detB ℓ.toDomainSeq.toDomSeq) (hyZ : y ∉ ℓ.treatedRegion 𝒳)
    (hyY : ∀ z ∉ (C.pi n ℓ.ord_le).unionSites Y₁, (C.pi n ℓ.ord_le).side ≤ dinf y z) :
    h𝒳.thirdGauge hL 𝔫 Y₁ 𝒜₁ E₁ υ₁ g₁ J₁
        (h𝒳.thirdTransform hL 𝔫.toBoundaryParams.eMc κ₁ v χ kX k₂) y =
      (g₃ (ℓ.firstFlowArgument P 𝒳 𝔫 R s z 𝒜₃ E₃ B 𝔄 H₃) y)⁻¹ *
        (g₂ ⟨J₂.toFlowBase, 𝒜₂ J₂, E₂ J₂⟩ y)⁻¹ * (g₁ ⟨J₁.toFlowBase, 𝒜₁ J₁, E₁ J₁⟩ y)⁻¹ := by
  rw [thirdGauge_eq_mul_inv hχ hl₁ hyB hyZ hyY, hk₂,
    secondGauge_eq_mul_inv hl₂ hyB hyZ fun z hz ↦ hyY z fun h ↦ hz (hY₁₂ h), hk₃,
    firstTransform_eq_inv hl₃ hyB hyZ fun z hz ↦ hyY z fun h ↦ hz (hY₂₃ (hY₁₂ h))]

end Away

end AreSmallOld

end Label

end CoreLean.WilsonLoop
