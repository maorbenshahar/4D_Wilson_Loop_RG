module

public import CoreLean.WilsonLoop.Core.LastStageNear
public import CoreLean.WilsonLoop.Core.WilsonBodyOuterData

/-!
# The last stage of a component against a minimiser near it, with decay

`Core/LastStageNear.lean` bounds the averages of the configuration `U^{(N)}_{n,X}` of the last stage
of a component and of a minimal configuration `F` near it by a multiple of `B₃a + δ`, where `a` is
the regularity constant of the data and `δ` their distance.  In the constraint field of the third
link (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `eq:third-constraint`) the constant `a` may
enter with an exponentially small factor only (`eq:boundary-smallness`).  This file proves this
bound at the bonds in `X^{∼-1}` away from the collar of `∂𝒲₂`, from `lem:two-averages`: the averages
of the two are within `δ` of each other on the layers of the common finer sequence, except next to
`∂𝒲₂` and next to `∂X`, and these bonds are far from `X^{∼-1}` outside the collar.

## Main statements

In `CoreLean.WilsonLoop.Label.AreSmallOld`:

* `le_siteDist_of_mem_chainStrip`: the weighted distance from `∂𝒲₂` out of its collar.
* `exists_bondDeviation_averages_le_exp_of_isLastStageNear`: the averages of the last stage and of a
  minimiser near it are within `A (δ + a e^{-δ₂MR_n/8})`.

## References

* Core, `lem:boundary-field-third`, `eq:third-constraint`, `lem:two-averages`, `lem:stage-frame`,
  `lem:distance`(ii), `eq:separation`, `eq:boundary-smallness`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SupportField

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- **The weighted distance out of the collar of `∂𝒲₂`** (Core, `lem:distance`(ii),
`eq:separation`): in a sequence whose domains lie in those of the old sequence, the collar
`𝒲₃ \ 𝒲₁` has the layers `i ≤ h` only.  So from a site next to `∂𝒲₂` to one within `2a_h` of the
outside of the collar the weighted distance is at least `M R_{h+1}`. -/
theorem le_siteDist_of_mem_chainStrip (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {eMc : ℕ}
    (heMc : eMc + 2 ≤ C.eM) {e R : ℕ} [NeZero R] {he : e ≤ C.mT} {D : DomainSeq C.toScales e he R}
    (hD : D.Ω (P.oldOrder n + 1) ⊆ ℓ.chainOldΩ P 𝒳 (P.oldOrder n + 1)) {x y : Site C.size}
    (hy : y ∈ ℓ.chainStrip P 𝒳 (C.L ^ P.oldOrder n + C.minimalDepthBound eMc (P.oldOrder n)))
    (hx : ∃ w ∉ ℓ.chainCollar P 𝒳, dinf x w ≤ 2 * C.L ^ P.oldOrder n) :
    (C.M : ℝ) * C.R (P.oldOrder n + 1) ≤ D.siteDist x y := by
  obtain ⟨w, hw, hxw⟩ := hx
  have hhalf := minimalDepthBound_add_le_half_chainWidth (n := n) (P := P) hL heMc
  have hLe := Nat.le_mul_of_pos_left (C.L ^ P.oldOrder n) (pow_pos C.L_pos eMc)
  have hw₁ := h𝒳.chainWidth_lt_dinf_add hy hw
  have hw₂ := dinf_triangle y x w
  have hyx := dinf_comm y x
  refine le_trans ?_ (D.div_pow_le_siteDist_of_ball (m := P.oldOrder n)
    (r := chainWidth C n P / 2) (fun v hv hvΩ ↦ ?_) (by omega))
  · rw [le_div_iff₀ (pow_pos (by exact_mod_cast C.L_pos) _)]
    have : C.M * C.R (P.oldOrder n + 1) * C.L ^ P.oldOrder n ≤ chainWidth C n P / 2 := by
      rw [Nat.le_div_iff_mul_le two_pos, chainWidth, pow_succ, ← mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast this
  · have hvc : v ∈ ℓ.chainCollar P 𝒳 := by
      by_contra h
      have := h𝒳.chainWidth_lt_dinf_add hy h
      omega
    exact disjoint_left.1 h𝒳.disjoint_chainCollar_chainOldΩ hvc (hD hvΩ)

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **The averages of the last stage and of a minimiser near it, away from the bonds at which their
data differ** (Core, the proof of `lem:boundary-field-third`, `lem:two-averages`,
`lem:stage-frame`(ii)).  Let `F` be the axial minimiser on a support `Y` for data which are near
those of the last stage of `X` (`IsLastStageNear`), with the regularity constant `a` and the
distance `δ` of the data.  Let `b` be a bond of `T^{(i)}` with its blocks in `Y` and both ends in
`X^{∼-1}`, with an end in the domain of its scale of `D` localised to `X`, and not with both ends in
the collar `𝒲₃ \ 𝒲₁`.  Then the averages of `U^{(N)}_{n,X}` and of `F` at `b` are within
`A (δ + a e^{-δ₂MR_n/8})` of each other.

The data differ by more than `δ` next to `∂𝒲₂`, at the distance `M R_{h+1}` from `b`, and on the
outer bonds of the localisation, next to `∂X`, at the distance `¼ M R_n`.  The Core has in `ω_X` the
rate `e^{-¼δ₂MR_{h+1}}`; both are smaller than every power of `ĝ_n`, since `R_n ≥ (log ĝ_n⁻²)^r`
with `r ≥ 2`.  The constant `A` and the threshold `c₀` depend on `K`, on the numbers `Q` of
`lem:two-averages` and on `cA` only, not on the block size. -/
theorem exists_bondDeviation_averages_le_exp_of_isLastStageNear {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) {L : ℕ} (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ (Q : LocalisedBackgroundConstants) {cA : ℝ}, 0 < cA →
    ∃ A : ℝ, 1 ≤ A ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {eMc : ℕ} {Kd : BackgroundFieldNumbers},
      K.TwoAveragesComparison hr hG eMc Kd Q cA → Cs ≤ Q.Cs →
      ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
      {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L}
      {D : DomainSeq C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.heMc 27}
      {heM₁ : K.eM₁ ≤ C.mT + C.k} (Y : D.Support K.eM₁ heM₁ K.R₂)
      {W V : Data G C.toScales} {a δ : ℝ}, 0 ≤ a → 0 ≤ δ → a ≤ K.a₁v → K.B₃ * a ≤ cs →
      K.IsOperationClass Kd eMc (K.B₃ * a) → a ≤ c₀ → δ ≤ c₀ →
      IsLastStageNear h𝒳 hX hL 𝔫 D Y.sites W V a δ → ∀ {U F : GField G C.size},
      restrict ((C.pi n ℓ.ord_le).unionSites X) U = (h𝒳 X hX).stageMinimiser hL 𝔫 P.depth W →
      restrict Y.sites F = axialMinimiser 𝔫.cubeTest.hr D Y.sites 𝔫.cubeTest.hG
        (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) 𝔫.cubeTest.a₀v
          𝔫.cubeTest.a₁v V →
      ∀ {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}, C.bondCells hi b ⊆ Y.sites →
        b ∈ C.bondsWithin i hi (ℓ.componentInterior X) →
        b ∉ C.bondsWithin i hi (ℓ.chainCollar P 𝒳) →
        b ∈ C.bondsMeeting i hi ((D.localisedSeq 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁
          ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.heMc le_rfl le_rfl n ℓ.ord_le).Ω i) →
        bondDeviation (Data.averages 𝔫.cubeTest.hr U i) (Data.averages 𝔫.cubeTest.hr F i) b ≤
          ENNReal.ofReal (A * (δ + a * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)))) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ :=
    MinimiserConstants.exists_bondDeviation_averages_le_of_restrict hr hG K
  refine ⟨Cs, hCs, cs, hcs, fun Q cA hcA ↦ ?_⟩
  obtain ⟨A, hA, c₀, hc₀, H⟩ := H Q hcA
  refine ⟨2 * A + 1, by linarith, c₀, hc₀, ?_⟩
  intro eMc Kd hcomp hCsQ C 𝔫 hS h𝔱 n ℓ P 𝒳 h𝒳 X hX hL D heM₁ Y W V a δ ha hδ haK hac hcl hac₀ hδc₀
    hD U F hU hF i hi b hbY hbI hbc hbΩ
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  have hX' := h𝒳 X hX
  have hlt := hX'.oldOrder_lt
  have hin' : P.oldOrder n + 1 ≤ C.k := (Nat.succ_le_of_lt hlt).trans ℓ.ord_le
  have hbX := Scales.bondsWithin_mono (componentInterior_subset X) hbI
  obtain ⟨hI₁, hI₂⟩ := Scales.mem_bondsWithin.1 hbI
  obtain ⟨hX₁, hX₂⟩ := Scales.mem_bondsWithin.1 hbX
  have hY₁ := hbY (C.centre_mem_bondCells_left hi b)
  have hY₂ := hbY (C.centre_mem_bondCells_right hi b)
  have hbXY : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X ∩ Y.sites) :=
    Scales.mem_bondsWithin.2 ⟨mem_inter.2 ⟨hX₁, hY₁⟩, mem_inter.2 ⟨hX₂, hY₂⟩⟩
  have HY := (hS.minimiserHyp hS.eMc_eq.ge D Y).toMinimiserUniquenessHyp
  set D' := D.localisedSeq 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ ((C.pi n ℓ.ord_le).unionSites X)
    𝔫.cubeTest.heMc le_rfl le_rfl n ℓ.ord_le with hD'
  have hDn : D.Ω (n + 1) = ∅ := by
    refine subset_empty.1 ((hD.subset_Ω _).trans ((chainCutΩ_subset_chainOldΩ _).trans ?_))
    rw [chainOldΩ_of_gt n.lt_succ_self]
  have hD'n : D'.Ω (n + 1) = ∅ := DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self
  have hold (j : ℕ) : D'.Ω j ⊆ ℓ.chainOldΩ P 𝒳 j := fun x hx ↦
    chainCutΩ_subset_chainOldΩ j (hD.subset_Ω j (mem_inter.1 hx).1)
  have hwidth := 𝔫.toBoundaryParams.thirtyTwo_mul_le_width hL n
  have hMcn := Nat.le_mul_of_pos_left (C.L ^ n) (pow_pos C.L_pos 𝔫.cubeTest.eMc)
  change 32 * (C.L ^ 𝔫.cubeTest.eMc * C.L ^ n) ≤ _ at hwidth
  -- the bonds near the complement of `X` are far from `X^{∼-1}`
  have hfar {z y : Site C.size} (hz : z ∈ ℓ.componentInterior X)
      (hy : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites X)ᶜ
        ((4 * C.L ^ 𝔫.cubeTest.eMc + 1) * C.L ^ n)) :
      C.M * C.R n * C.L ^ n ≤ dinf z y + 5 * (C.L ^ 𝔫.cubeTest.eMc * C.L ^ n) := by
    obtain ⟨v, hv, hyv⟩ := mem_siteNbhd.1 hy
    have h₁ := distGE_componentInterior X 1 z hz v hv
    have h₂ := dinf_triangle z y v
    rw [add_mul, one_mul, mul_assoc] at hyv
    rw [one_mul] at h₁
    omega
  have E := fun j (hj : j ≤ C.k) c hc hcXY ↦
    hD.bondDeviation_averages_le_or_isLayerReference hS HY ha (hS.a₁v_eq ▸ haK) hU hF
      (j := j) hj (b := c) hc hcXY
  have hexp : 0 ≤ a * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by positivity
  obtain hbw | hbl := DomainSeq.bondsWithin_or_mem_layerBonds (by norm_num) D' hi hbΩ
  swap
  · -- a bond of a layer in `X^{∼-1}`: both averages are data
    rcases E i hi b hbl hbXY with h | ⟨⟨-, hs⟩ | hs, -⟩
    · refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      nlinarith
    · exact absurd (h𝒳.le_oldOrder_and_mem_bondsWithin_chainCollar hL 𝔫.eMc_add_two_le
        (Scales.bondsMeeting_mono (hold i) hbΩ) hs).2 hbc
    · have hnear := DomainSeq.bondsWithin_siteNbhd_of_notMem_layerBonds (by omega) 𝔫.M₁_le hDn hbl
        hs
      have := hfar hI₁ (Scales.mem_bondsWithin.1 hnear).1
      rw [dinf_self] at this
      have := pow_pos C.L_pos n
      omega
  -- the two minimal configurations on the localised sequence
  have hmT : 𝔫.cubeTest.eMc + 1 ≤ C.mT + C.k := by
    have := 𝔫.eMc_add_two_le; have := C.eM_le_mT; omega
  have hX₀ : (C.grid (𝔫.cubeTest.eMc + 1) hmT).IsUnion ((C.pi n ℓ.ord_le).unionSites X) :=
    𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi (CubeGrid.isUnion_unionSites X)
  have hR₂ : K.R₂ * C.L ^ K.eM₁ ≤ C.L ^ 𝔫.cubeTest.eMc := by
    simpa only [MinimiserConstants.M₁_def, hS.eMc_eq] using hS.R₂_mul_M₁_le
  let Z := Y.localisedInter (heMc := 𝔫.cubeTest.heMc) (heMc_le := le_rfl) (hR := le_rfl)
    (hp := ℓ.ord_le) hX₀
    ((K.eM₁_le_of_mul_le hS.R₂_mul_M₁_le).trans
      (hS.eMc_eq.ge.trans (Nat.le_succ _))) hS.cubeTest_M₁_pos hR₂
  have hZ : Z.sites = (C.pi n ℓ.ord_le).unionSites X ∩ Y.sites := rfl
  have hUe := hU.trans (hX'.stageMinimiser_eq hL 𝔫
    (hS.minimiserHyp_stageLocalSeq hX' hL P.depth).toMinimiserUniquenessHyp W)
  have HU := (hS.minimiserHyp_stageLocalSeq hX' hL P.depth).toMinimiserUniquenessHyp
  have hcells : C.bondCells hi b ⊆ Z.sites ∩ D'.Ω i := by
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbw
    have hin : i ≤ n := by
      by_contra h
      rw [DomainSeq.localisedSeq_Ω_of_lt (not_le.1 h)] at h₁
      exact notMem_empty _ h₁
    exact subset_inter (subset_inter (C.bondCells_subset hi ((CubeGrid.isUnion_unionSites X).of_dvd
      ((Scales.cells_side_dvd_cells hi ℓ.ord_le hin).trans (C.cells_side_dvd_pi ℓ.ord_le))) hX₁ hX₂)
        hbY) (C.bondCells_subset hi (D'.isUnion_cells hi) h₁ h₂)
  have hregU : K.IsRegularMinimiser 𝔫.cubeTest.hr hG (hX'.stageLocalSeq hL 𝔫 P.depth)
      ((C.pi n ℓ.ord_le).unionSites X) (a / 2) (hX'.stageLocalData hL 𝔫 P.depth W) U := by
    refine .of_restrict_eq (a₁v := K.a₁v) (B₃ := K.B₃) ?_ (by linarith) ?_ ?_
    · rw [← hS.a₀v_eq, ← hS.a₁v_eq]
      exact HU
    · rw [mul_div_cancel₀ _ two_ne_zero]
      exact hD.isRegularData_stage
    · rw [hUe, h𝔱.transport_eq, hS.a₀v_eq, hS.a₁v_eq]
  have hregF : K.IsRegularMinimiser 𝔫.cubeTest.hr hG D Y.sites (a / 2) V F := by
    refine .of_restrict_eq (a₁v := K.a₁v) (B₃ := K.B₃) ?_ (by linarith) ?_ ?_
    · rw [← hS.a₀v_eq, ← hS.a₁v_eq]
      exact HY
    · rw [mul_div_cancel₀ _ two_ne_zero]
      exact hD.isRegularData
    · rw [hF, hS.a₀v_eq, hS.a₁v_eq]
  have hfit {R : ℕ} (hR : 0 < R) (S : DomainSeq C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.heMc R) :
      K.Fits S := hS.fits hS.eMc_eq.ge hR S
  have h2 : 2 * K.B₃ * (a / 2) = K.B₃ * a := by ring
  have key := H hS.isMinimalOrbit hcomp hCsQ (a := a / 2) (η := δ) (β := δ) (by positivity)
    (by linarith) (h2.trans_le hac) (by rwa [h2]) hδ hδ (by linarith) hδc₀ hδc₀
    (D := D') (D₁ := hX'.stageLocalSeq hL 𝔫 P.depth) (D₂ := D) Z
    (hS.stageSupport hX' hL P.depth) Y (hfit (by norm_num) D') hS.eMc_eq.ge le_rfl
    (hfit (by norm_num) _) (hfit (by norm_num) D)
    (fun j x hx ↦ h𝒳.cutSeqOn_Ω_subset_stageLocalSeq hX hL 𝔫 j
      (mem_inter.2 ⟨hD.subset_Ω j (mem_inter.1 hx).1, (mem_inter.1 hx).2⟩))
    (fun j ↦ DomainSeq.localisedSeq_Ω_subset j) inter_subset_left inter_subset_right
    hregU hregF
    (fun j hj c hc hcZ ↦ ?_) hi hcells (d := C.M * C.R n / 4) fun z hz j hj c hc hcZ hne y hy ↦ ?_
  · rw [bondDeviation_comm]
    refine key.trans (ENNReal.ofReal_le_ofReal ?_)
    have e : Real.exp (-(Q.δ₂ / 2 * (C.M * C.R n / 4 : ℝ))) =
        Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by ring_nf
    rw [e]
    have e₁ : δ * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) ≤ δ :=
      mul_le_of_le_one_right hδ (Real.exp_le_one_iff.2 (neg_nonpos.2 (by
        have := Q.δ₂_pos; positivity)))
    set E := Real.exp (-(Q.δ₂ * C.M * C.R n / 8))
    calc A * (δ + (a / 2 + δ) * E) ≤ A * (2 * (δ + a * E)) := by gcongr; linarith
      _ ≤ _ := by nlinarith
  · -- the data and the averages
    refine (E j hj c hc hcZ).imp (fun h ↦ (bondDeviation_comm ..).trans_le h) ?_
    rintro ⟨-, A₁, A₂, h₁, h₂, h⟩
    exact ⟨A₁, A₂, h₁, h₂, (bondDeviation_comm ..).trans_le h⟩
  · -- the distance
    set x := (C.cells i hi).centre z
    have hzI : x ∈ ℓ.componentInterior X := by
      rcases mem_bondEnds.1 hz with rfl | rfl <;> assumption
    set m := D'.toDomSeq.sc x with hm
    have hmΩ : x ∈ D'.Ω m := DomainSeq.mem_toDomSeq_Ω _ |>.1 ((D'.toDomSeq.mem_iff _ _).2 le_rfl)
    have hbcx : dinf x (SmallFieldBlocks.bc D'.toDomSeq x) ≤ C.L ^ m :=
      (SmallFieldBlocks.dinf_bc_lt _ _).le
    rcases (E j hj c hc hcZ).resolve_left (fun h ↦ hne ((bondDeviation_comm ..).trans_le h)) with
      ⟨⟨hjh, hs⟩ | hs, -⟩
    · -- a bond next to the surface
      have hR : (C.R n : ℝ) ≤ C.R (P.oldOrder n + 1) := by
        exact_mod_cast C.R_anti (Nat.succ_le_of_lt hlt) ℓ.ord_le
      have hMR : (C.M : ℝ) * C.R n / 4 ≤ C.M * C.R (P.oldOrder n + 1) := by
        have : (C.M : ℝ) * C.R n ≤ C.M * C.R (P.oldOrder n + 1) := by gcongr
        have : (0 : ℝ) ≤ C.M * C.R n := by positivity
        linarith
      refine hMR.trans (h𝒳.le_siteDist_of_mem_chainStrip hL 𝔫.eMc_add_two_le (hold _) ?_ ?_)
      · -- both ends of the bond are near the surface
        have hjL : C.L ^ j ≤ C.L ^ P.oldOrder n := Nat.pow_le_pow_right C.L_pos hjh
        obtain ⟨u, hu, hus⟩ : ∃ u ∈ bondEnds c, (C.cells j hj).centre u ∈
            ℓ.chainStrip P 𝒳 (C.minimalDepthBound 𝔫.cubeTest.eMc (P.oldOrder n)) :=
          (Scales.mem_bondsMeeting.1 hs).elim (⟨_, mem_bondEnds.2 (.inl rfl), ·⟩)
            (⟨_, mem_bondEnds.2 (.inr rfl), ·⟩)
        exact mem_chainStrip_of_dinf_le hus (((C.cells j hj).dinf_centre_le_of_mem_bondEnds hy
          hu).trans hjL)
      · by_cases hmh : m ≤ P.oldOrder n
        · -- a block of a scale `≤ h`, and the end of the bond outside the collar
          have him : i ≤ m := (D'.toDomSeq.mem_iff _ _).1 (DomainSeq.mem_toDomSeq_Ω _ |>.2 <| by
            obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbw
            rcases mem_bondEnds.1 hz with rfl | rfl <;> assumption)
          obtain ⟨u, hu, huc⟩ : ∃ u ∈ bondEnds b, (C.cells i hi).centre u ∉ ℓ.chainCollar P 𝒳 := by
            by_contra! h
            exact hbc (Scales.mem_bondsWithin.2 ⟨h _ (mem_bondEnds.2 (.inl rfl)),
              h _ (mem_bondEnds.2 (.inr rfl))⟩)
          refine ⟨_, huc, (dinf_triangle _ x _).trans ?_⟩
          have h₁ : dinf x ((C.cells i hi).centre u) ≤ C.L ^ i :=
            (C.cells i hi).dinf_centre_le_of_mem_bondEnds hz hu
          have h₂ : C.L ^ i ≤ C.L ^ m := Nat.pow_le_pow_right C.L_pos him
          have h₃ : C.L ^ m ≤ C.L ^ P.oldOrder n := Nat.pow_le_pow_right C.L_pos hmh
          rw [dinf_comm _ x]
          omega
        · -- a block of a scale `> h` lies outside the collar
          refine ⟨SmallFieldBlocks.bc D'.toDomSeq x, fun h ↦ ?_, by simp⟩
          refine disjoint_left.1 h𝒳.disjoint_chainCollar_chainOldΩ h (hold _
            (D'.Ω_anti (Nat.succ_le_of_lt (not_le.1 hmh)) ?_))
          rw [D'.bc_toDomSeq_eq_centre_cubeOf]
          exact ((D'.isUnion_cells (D'.toDomSeq.sc_le x)).centre_mem_iff _).2
            (D'.isUnion_cells (D'.toDomSeq.sc_le x) x hmΩ)
    · -- an outer bond of the localisation
      have hnear := Scales.mem_bondsWithin.1
        (DomainSeq.bondsWithin_siteNbhd_of_notMem_layerBonds (by omega) 𝔫.M₁_le hDn hc hs)
      have hyn : (C.cells j hj).centre y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites X)ᶜ
          ((4 * C.L ^ 𝔫.cubeTest.eMc + 1) * C.L ^ n) := by
        rcases mem_bondEnds.1 hy with rfl | rfl
        exacts [hnear.1, hnear.2]
      have h₁ := hfar hzI hyn
      have hmn : C.L ^ m ≤ C.L ^ n :=
        Nat.pow_le_pow_right C.L_pos (DomainSeq.le_of_mem_Ω hD'n hmΩ)
      have h₂ := dinf_triangle x (SmallFieldBlocks.bc D'.toDomSeq x) ((C.cells j hj).centre y)
      refine le_trans ?_ (D'.dinf_div_pow_le_siteDist hD'n _ _)
      rw [le_div_iff₀ (pow_pos (by exact_mod_cast C.L_pos) _), div_mul_eq_mul_div,
        div_le_iff₀ (by norm_num), mul_comm _ (4 : ℝ)]
      exact_mod_cast (show C.M * C.R n * C.L ^ n ≤ 4 * dinf (SmallFieldBlocks.bc D'.toDomSeq x)
        ((C.cells j hj).centre y) by omega)

end Label.AreSmallOld

end CoreLean.WilsonLoop
