module

public import CoreLean.WilsonLoop.Core.ThirdInsideGlue
public import CoreLean.WilsonLoop.Core.ThirdPairCurrentEnds

/-!
# The third move up to one unit beyond the surface strip

## Main statements

* `MinimiserConstants.IsMinimalOrbit.exists_surfaceMove_near` gives a single third move
  on the annulus, with bounds throughout the enlarged strip.
* `Label.IsThirdInside.withSurface` inserts this move while preserving the first two.
* `Label.AreSmallOld.surfaceBound_of_mem_siteNbhd` passes the estimates to the glued fields.
  In particular the bound of the second difference holds at a bond beginning outside
  `K₂` and ending in `K'₂`.

## Implementation notes

The comparison reads the whole unit cube, of radius `2a_h`. We measure the distance
to a nonzero row from the centre of the block of any site of that cube. The extra
`a_h` still leaves at least half the width of the collar.

## References

Core, `prop:third-inside`, proof of the third identity and the modulus,
`eq:third-inside-bounds`, `prop:third-pair`(vi).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa SmallFieldBlocks

variable {N : ℕ} {G : GaugeGroup N} {S : Scales}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx}

variable {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}

/-- The radius `σ/4 + a_h` of the enlarged strip in lattice steps, in the proof of
`eq:third-inside-bounds`. -/
def surfaceRadius (C : CubeSystem) (n : ℕ) (P : OperationParams) : ℕ :=
  C.L ^ P.oldOrder n + chainWidth C n P / 4

/-- The enlarged strip lies within half the width of the collar (`prop:third-inside`). -/
theorem two_mul_surfaceRadius_le (hL : 28 ≤ C.L) (n : ℕ) (P : OperationParams) :
    2 * surfaceRadius C n P ≤ chainWidth C n P := by
  have h : 28 * C.L ^ P.oldOrder n ≤ chainWidth C n P := by
    rw [chainWidth, pow_succ, mul_comm (C.L ^ P.oldOrder n)]
    exact (Nat.mul_le_mul_right _ hL).trans (Nat.le_mul_of_pos_left _
      (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)))
  unfold surfaceRadius
  omega

/-- The weighted distance used in the comparison for the third line of
`eq:third-inside-bounds`, with the centre of the unit cube in the enlarged strip. -/
theorem IsSmallOld.half_le_siteDist_of_mem_surfaceCube (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) {x y z : Site C.size}
    (hx : x ∈ ℓ.chainStrip P.toOperationParams {X} (surfaceRadius C n P.toOperationParams))
    (hz : z ∈ (ℓ.boxSurfaceSeq P X 𝔫).unitCube x)
    (hy : y ∈ siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 1)
      ((4 * C.L ^ 𝔫.cubeTest.eMc + 1) * C.L ^ P.oldOrder n)) :
    (1 / 2 : ℝ) * (C.L * C.M * C.R (P.oldOrder n + 1)) ≤ (ℓ.boxSurfaceSeq P X 𝔫).siteDist
      (bc (ℓ.boxSurfaceSeq P X 𝔫).toDomSeq z) y := by
  set D := ℓ.boxSurfaceSeq P X 𝔫
  have hΩ : D.Ω (P.oldOrder n + 1) = ∅ := boxSurfaceSeq_Ω_succ_oldOrder
  have hpow (u) := Nat.pow_le_pow_right C.L_pos
    (DomainSeq.le_of_mem_Ω hΩ (mem_sdiff.1 (D.mem_sdiff_sc u)).1)
  have hd := (D.mem_unitCube.1 hz).trans (Nat.mul_le_mul_left 2 (hpow x))
  have hb := (dinf_bc_lt D.toDomSeq z).trans_le (hpow z)
  obtain ⟨v, hv, hyv⟩ := mem_siteNbhd.1 hy
  have hfar := hX.chainWidth_lt_dinf_add hx (Or.inl hv)
  have hwidth := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hL 3)).trans
    (pow_three_mul_le_chainWidth (n := n) (P := P.toOperationParams) 𝔫.eMc_add_two_le)
  have hpos := Nat.le_mul_of_pos_left (C.L ^ P.oldOrder n) (pow_pos C.L_pos 𝔫.cubeTest.eMc)
  have hpath := (dinf_triangle v y x).trans (Nat.add_le_add_left
    ((dinf_triangle y (bc D.toDomSeq z) x).trans (Nat.add_le_add_left
      (dinf_triangle (bc D.toDomSeq z) z x) _)) _)
  rw [dinf_comm v y, dinf_comm y (bc _ _), dinf_comm (bc _ _) z] at hpath
  rw [add_mul, one_mul, mul_assoc] at hyv
  unfold surfaceRadius at hfar
  have hkey : chainWidth C n P.toOperationParams ≤ 2 * dinf (bc D.toDomSeq z) y := by omega
  refine le_trans ?_ (DomainSeq.dinf_div_pow_le_siteDist _ hΩ _ y)
  rw [le_div_iff₀ (pow_pos (by exact_mod_cast C.L_pos) _)]
  have hreal : (C.M : ℝ) * C.R (P.oldOrder n + 1) * (C.L : ℝ) ^ (P.oldOrder n + 1) ≤
      2 * (dinf (bc D.toDomSeq z) y : ℝ) := by exact_mod_cast hkey
  rw [pow_succ] at hreal
  linarith

end Label

section Comparison

open GaugeGroup

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- The third identity of `eq:third-inside` with its estimate on the entire strip of
radius `σ/4 + a_h`. We use the comparison with trivial data before restricting its
bounds to `K₂`, so the same gauge and form work on both sides of the edge. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_surfaceMove_near
    (hK : K.IsMinimalOrbit hr hG) {Q : ComparisonConstants}
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ (a C : ℝ) (m : ℕ), 0 < a ∧ a ≤ K.a₁v ∧ 0 ≤ C ∧
      ∀ ⦃T : CubeSystem⦄ ⦃n : ℕ⦄ ⦃ℓ : Label T n⦄ ⦃P : ROperationParams⦄
        ⦃X : Finset (T.pi n ℓ.ord_le).Idx⦄ ⦃𝔫 : StageNumbers T G⦄ ⦃eMc : ℕ⦄,
        m ≤ eMc → 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports → 28 ≤ T.L →
        ℓ.IsSmallOld P.toOperationParams X → P.aStar ≤ a →
        ∀ ⦃V : Data G T.toScales⦄, ℓ.IsBoxHalfRegular P X 𝔫 V →
        ∃ (H : Form1 N T.size) (w : Site T.size → G.carrier),
          (∀ μ x, H μ x ∈ G.lie) ∧
          EqOnBondsIn (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1)
            ((ℓ.boxHalfMinimiser P X 𝔫 V).extend V.background).toConfig
            ((expMul (T.spacing 0 : ℂ) H 1).gauge fun x ↦ w x) ∧
          ∀ x ∈ ℓ.chainStrip P.toOperationParams {X} (Label.surfaceRadius T n P.toOperationParams),
            IsMoveBoundAt (1 : GField G T.size) H (fun z ↦ (w z : (Matrix (Fin N) (Fin N) ℂ)ˣ))
              (P.oldOrder n) x
              (C * Real.exp (-(Q.δ₂ / 4 * (T.L * T.M * T.R (P.oldOrder n + 1)))) * P.aStar) := by
  obtain ⟨A, B₀, a, ϱ, hA, hB₀, ha, ha₁, move⟩ := hK.exists_isComparisonMove_of_data_eq_one hQ
  obtain ⟨m, hm⟩ := exists_blockSize K.one_lt_L ϱ Q.δ₂_pos
  refine ⟨a, 2 * (L ^ 3 * (max 1 Q.Ctm * A * B₀)), m, ha, ha₁, by positivity, ?_⟩
  intro T n ℓ P X 𝔫 eMc heMc hS h𝔱 hL hX haS V hV
  obtain rfl : T.L = L := hS.L_eq
  obtain rfl : 𝔫.cubeTest.r = r := hS.r_eq
  obtain rfl : 𝔫.cubeTest.eMc = eMc := hS.eMc_eq
  have hM := 𝔫.eMc_add_two_le
  have hmT := T.eM_le_mT
  have hw := Label.minimalDepthBound_add_le_half_chainWidth (n := n)
    (P := P.toOperationParams) hL hM
  have hp := Nat.le_mul_of_pos_left (T.L ^ P.oldOrder n) (pow_pos T.L_pos 𝔫.cubeTest.eMc)
  have hk := (P.oldOrder_le n).trans ℓ.ord_le
  have hnear : ∀ z ∈ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ,
      z ∈ siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜᶜ
        ((4 * T.L ^ 𝔫.cubeTest.eMc + 1) * T.L ^ P.oldOrder n) →
      z ∈ (ℓ.boxHalfSeq P X 𝔫).Ω (P.oldOrder n) := by
    rw [compl_compl]
    intro z hz hz'
    obtain ⟨y, hy, hd⟩ := mem_siteNbhd.1 hz'
    rw [add_mul, one_mul, mul_assoc, dinf_comm] at hd
    exact hX.oldNbhd_two_sdiff_subset_boxHalfSeq_Ω hL (mem_sdiff.2
      ⟨by_contra fun hn ↦ (hX.chainWidth_lt_dinf hy hn).not_ge (hd.trans (by omega)),
        mem_compl.1 hz⟩)
  obtain ⟨B, H, hH, w, hmove, heq, hnorm, hsupp⟩ := move (ℓ.boxHalfSeq P X 𝔫)
    (hS.fits le_rfl (by norm_num) _) (hS.boxHalfSupport hX) P.aStar_pos.le haS hV.1
    𝔫.cubeTest.heMc le_rfl le_rfl hk (Y := (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ) (hg := by omega)
    (by omega) hS.cubeTest_M₁_pos hS.M₁_le (K.eM₁_le_of_mul_le hS.R₂_mul_M₁_le) hS.R₂_mul_M₁_le
    (hm _ heMc).1 (hX.isUnion_grid_oldNbhd_oldOrder (by omega) 1).compl
    (Label.isUnion_cells_oldNbhd_oldOrder P.toOperationParams 1).compl
    (by simp [Label.boxHalfSeq_Ω_succ_oldOrder]) hnear
    (fun j hj b _ hb ↦ Label.boxHalfData_of_notMem hj fun h ↦ by
      obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
      exact (Scales.mem_bondsMeeting.1 h).elim (mem_compl.1 (mem_inter.1 h₁).1)
        (mem_compl.1 (mem_inter.1 h₂).1))
  refine ⟨H, w, hH, ?_, fun x hx ↦ ?_⟩
  · rw [HistoryTests.MinimiserSetting.boxHalfSupport_sites, inter_comm, ← sdiff_eq_inter_compl,
      hX.boxHalfSites_sdiff_oldNbhd] at heq
    rw [hS.boxHalfMinimiser_eq hX, h𝔱.transport_eq]
    have h := eqOnBondsIn_of_restrict_spacingMove (S := T.toScales) (hH := hH) (w := w) heq
    rw [GField.toConfig_one] at h
    exact ((SupportField.eqOnBondsIn_extend V.background 1 _).mono
      ((hX.boxHalfSites_sdiff_oldNbhd 1).ge.trans sdiff_subset)).trans h
  have hsc := hX.sc_boxSurfaceSeq_of_mem_chainStrip hL (𝔫 := 𝔫) hS.M₁_le
    (by unfold Label.surfaceRadius; rw [mul_assoc]; omega) hx
  have hfit := hS.fits (R := 27) le_rfl (by norm_num) (ℓ.boxSurfaceSeq P X 𝔫)
  have h := hmove.isMoveBoundAt hA hfit.two_mul_L_le (by omega) (x := x) (t := 0)
    (.one le_rfl) (by unfold WalkLocal.retainedVectorSchauderGaugeCutoff; positivity)
    le_rfl (mul_nonneg hB₀ P.aStar_pos.le) (d := 1 / 2 * (T.L * T.M * T.R (P.oldOrder n + 1)))
    fun z hz ↦ DomainSeq.RowDistGE.rowSplitLE (fun j hj b hb hBb ↦
      hX.half_le_siteDist_of_mem_surfaceCube hL hx hz
        (by simpa only [compl_compl] using (Scales.mem_bondsWithin.1 (hsupp j hj b hb hBb)).1))
      hnorm
  change IsMoveBoundAt _ _ _ ((ℓ.boxSurfaceSeq P X 𝔫).toDomSeq.sc x) x _ at h
  rw [hsc] at h
  apply h.mono
  refine le_of_eq ?_
  ring_nf

end Comparison

/-- Change only the third move of `eq:third-inside`. In particular the holomorphic
functions of the argument and the last-test field are unchanged. -/
def ThirdInsideFields.withSurface (F : ThirdInsideFields G S)
    (H : Form1 N S.size) (w : Site S.size → G.carrier) : ThirdInsideFields G S :=
  { F with surfaceForm := H, surfaceGauge := w }

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx}

/-- Use the third move with a wider strip in `prop:third-inside`, at any common bound
covering its rate. The first and second moves need no new estimates. -/
theorem IsThirdInside.withSurface {X : Finset (C.pi n ℓ.ord_le).Idx}
    {F : ThirdInsideFields G C.toScales} {cr c : Config N C.size} {β e q : ℝ} {d d' : ℕ}
    (h : ℓ.IsThirdInside P X cr c F β e d) {H : Form1 N C.size} {w : Site C.size → G.carrier}
    (hH : ∀ μ x, H μ x ∈ G.lie)
    (heq : EqOnBondsIn (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1)
      F.half.toConfig ((expMul (C.spacing 0 : ℂ) H 1).gauge fun x ↦ w x))
    (hb : ∀ x ∈ ℓ.chainStrip P.toOperationParams {X} d',
      IsMoveBoundAt (1 : GField G C.size) H (fun z ↦ (w z : GLN)) (P.oldOrder n) x q)
    (hβ : 0 < β) (hβ' : β < 1) (he : insideFactor β * q ≤ e) :
    ℓ.IsThirdInside P X cr c (F.withSurface H w) β e d' where
  __ := h
  surface_mem := hH
  surface_eq := heq
  surface_le x hx := (hb x hx).insideBound hβ hβ' he

namespace AreSmallOld

variable {F : {X // X ∈ 𝒳 ∧ X ⊆ Y} → ThirdInsideFields G C.toScales}
  {β e : ℝ} {cr : Config N C.size} {D : ThirdPairData N C.toScales}
  (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hL : 28 ≤ C.L)
  (hF : ∀ X, ℓ.IsThirdInside P X.val cr D.third (F X) β e (surfaceRadius C n P.toOperationParams))
include h𝒳 hY hL hF

/-- The third line of `eq:third-inside-bounds` on the sites within `a_h` of `K₂`, for the
same glued fields as in `isThirdPairInside_glue`. -/
theorem surfaceBound_of_mem_siteNbhd {x : Site C.size}
    (hx : x ∈ siteNbhd (ℓ.thirdSurface P 𝒳 Y) (C.L ^ P.oldOrder n)) :
    InsideBoundAt C.toScales 1 (D.withInside (ℓ.glueThirdInside P 𝒳 Y F)).surfaceForm
      (D.withInside (ℓ.glueThirdInside P 𝒳 Y F)).surfaceGauge (P.oldOrder n) x β e := by
  obtain ⟨y, hy, hd⟩ := mem_siteNbhd.1 hx
  obtain ⟨X, hX⟩ := (h𝒳.mem_thirdSurface_iff hY).1 hy
  exact h𝒳.glueThirdInside_surface (X := X) hF hL (two_mul_surfaceRadius_le hL n _)
    (mem_chainStrip_of_dinf_le hX hd)

/-- The extra second-difference hypothesis at an incoming bond of `K'₂` in
`prop:third-pair`(vi), including a first end outside `K₂`. -/
theorem surface_second_le_of_end {x : Site C.size} {μ : Fin 4} {eMc : ℕ}
    (hx : x ∈ ℓ.thirdSurface P 𝒳 Y ∨ x + unit _ μ ∈ ℓ.thirdSurfaceNear P 𝒳 Y eMc) :
    C.spacing (P.oldOrder n) ^ 3 *
      ‖Ds2 (C.spacing 0 : ℂ) 1 (D1 (C.spacing 0 : ℂ) 1
        (D.withInside (ℓ.glueThirdInside P 𝒳 Y F)).surfaceForm) μ x‖ ≤ e := by
  refine (h𝒳.surfaceBound_of_mem_siteNbhd hY hL hF (x := x) (mem_siteNbhd.2 ?_)).second_le μ
  rcases hx with h | h
  · exact ⟨x, h, by simp⟩
  exact ⟨_, (mem_inter.1 h).1, (dinf_self_add_unit x μ).trans (Nat.one_le_pow _ _ C.L_pos)⟩

end AreSmallOld

end Label

end CoreLean.WilsonLoop

end
