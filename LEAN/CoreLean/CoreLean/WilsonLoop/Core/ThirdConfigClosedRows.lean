module

public import CoreLean.WilsonLoop.Core.ThirdConfigClosedCentre
public import CoreLean.WilsonLoop.Core.ThirdConfigDataBox

/-!
# A common bound for the rows of the third link

The two blocks of an exceptional row meeting a stage cut-off lie in the
range of the stage frame. On the other rows the surface estimate and the
last-stage datum of the box give the same uniform majorant.

## References

Core `prop:third-configuration` (ii), `lem:stage-frame`, `eq:third-smallness`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports

namespace Label.AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {ν : FlowNumbers} {Z : ℓ.ChainCentre G}
  {Cfl Cl cg e C₂₈ ϑcol ϑf ϑ t τ₀ ς β : ℝ} {Cβ : ℝ → ℝ}
  {Zr : MinimiserCentre G C.toScales} {Wp : Finset (Site C.size)}
  {B : FlowBase N C.toScales} {A : ℓ.ChainArguments N}
  {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {θ χ₂ : Site C.size → ℝ} {𝔄 A₀ y₃ 𝒜 y₂ H₁ H₂ : Form1 N C.size}
  {u₀ v k₃ h υ g₂ k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
  {D : ThirdPairData N C.toScales} {cr : Config N C.size} {ε : ℝ}
  {χ : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}

local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₂
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)
local notation "mc" => CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "hₛ" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2

variable {g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}

local notation "J₂" => secondPairArgument ℓ P 𝒳 𝔫 R s z Y₂ v A₀ θ B g₀ A y₃ k₃
local notation "output₂" => IsSecondOutput h𝒳 hL 𝔫 ν Y₃ Y₂ Zr Z Wp Cfl Cl e C₂₈ ϑcol ϑf
  ϑ cg Cβ t τ₀ ς B 𝔄 A h₀ v A₀ θ u₀ y₃ k₃ χ₂ J₂ h 𝒜 E υ y₂ g₂ k₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "V₂" => GField.toConfig (SupportField.extend 1 U₂)

open AverageHolo SequenceIndex RetainedGauge

variable {x : Site C.size}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "old" => chainOldSeq h𝒳 hL
local notation "near₉" => siteNbhd hole (9 * C.L ^ mc * C.L ^ hₛ)
variable {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}

local notation "lab" => Label.toDomainSeq ℓ
local notation "loc" => Label.labelSeqOn ℓ (StageNumbers.toBoundaryParams 𝔫) D₁
local notation "c₁" => thirdConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL Wp D₁ D₂ D₃ Z A
local notation "c₂" => secondConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL Wp D₂ D₃ Z A
local notation "Z₁" => Label.thirdLink (ROperationParams.toOperationParams P) 𝒳
  (StageNumbers.toBoundaryParams 𝔫) D₁ Z
local notation "V" => DomainSeq.linkData lab (ChainCentre.pairLabelData
  (ROperationParams.toOperationParams P) 𝒳 Z A D₁) (ChainArguments.form₁ A) c₂
local notation "supp" => D₁ ⊓ (Wp ⊔ Label.treatedRegion ℓ 𝒳)

variable {p sh : ℝ}
  {kX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "K₂" => Label.thirdSurface ℓ P 𝒳 Y₁
local notation "d₂" => movedForm (C.spacing 0) y₂ (-𝒜)
local notation "a₂" => secondForm ℓ P 𝒳 Y₂ v y₃ (FlowBase.form B) A₀
local notation "F₁" => ThirdPairData.surfaceFields D H₁ H₂ a₂ θ v
local notation "inner₁" => thirdInner (ℓ := ℓ) (P := P) (𝒳 := 𝒳) 𝔫 F₁ K₂ d₂ χ aX
local notation "S₂" => LocalisedSetting.linkSource 𝔖₂ (FlowNumbers.rate ν) β V₂ 𝒜 E
local notation "W₂" => expMul (C.spacing 0 : ℂ) y₂ (FlowBase.config B)
local notation "W₁" => expMul (C.spacing 0 : ℂ) inner₁ W₂
local notation "h₁" => thirdTransform h𝒳 hL mc (ThirdSurfaceFields.gauge F₁) v χ kX k₂

local notation "σ" => chainWidth C n (ROperationParams.toOperationParams P)
local notation "sc" => DomSeq.sc (DomainSeq.toDomSeq (Label.toDomainSeq ℓ))

omit [NeZero N] in
/-- The stage region of `lem:stage-frame` (ii) around a cut-off, in a
layer meeting the old domain. This covers both a pair of averaging
cells and a single cell of the determining partition. -/
theorem stage_region_of_dinf_le
    (hX : X ∈ 𝒳) {y z : Site C.size}
    (hz : z ∈ ℓ.stageCells P.toOperationParams X)
    (hy : dinf y z ≤ 2 * C.L ^ sc z) (hin : i ≤ n)
    (hxy : dinf x y ≤ 2 * C.L ^ i)
    (hq : ∃ q ∈ (old).Ω i, dinf x q ≤ 2 * C.L ^ i) :
    x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n) ∧
    (∀ w ∈ hole, σ ≤ 2 * dinf x w) ∧ x ∈ (C.pi n ℓ.ord_le).unionSites X := by
  classical
  obtain ⟨j, hj, b', hb, hbz⟩ := (mem_filter.1 hz).2
  have hsc : sc z ≤ j := by
    rw [← sc_bc]
    apply DomainSeq.sc_le_of_notMem
    intro h
    apply (mem_stageFineBonds.1 hb).2
    rcases hbz with hl | h₂
    · exact Scales.mem_bondsMeeting.2 (.inl (hl ▸ h))
    · exact Scales.mem_bondsMeeting.2 (.inr (h₂ ▸ h))
  have hd : dinf ((C.cells j (hj.trans_le ℓ.ord_le).le).centre b'.2)
      ((C.cells j (hj.trans_le ℓ.ord_le).le).centre (b'.2 + unit _ b'.1)) ≤ C.L ^ j :=
    (C.cells j (hj.trans_le ℓ.ord_le).le).dinf_centre_add_unit_le b'.2 b'.1
  obtain ⟨p, hp, hzp⟩ : ∃ p ∈ ℓ.stageDomain P.toOperationParams X j,
      dinf (bc ℓ.toDomainSeq.toDomSeq z) p ≤ C.L ^ j := by
    have hd' := hd
    rw [dinf_comm] at hd'
    rcases Scales.mem_bondsMeeting.1 (mem_sdiff.1 hb).1 with h | h <;> refine ⟨_, h, ?_⟩ <;>
      rcases hbz with e | e <;> rw [e]
    exacts [by simp, hd', hd, by simp]
  have hh : hₛ ≤ j := by
    by_contra! h
    rw [stageDomain_eq_empty_of_lt h] at hp
    exact notMem_empty p hp
  have hp' : p ∈ (old).Ω (j + 1) :=
    h𝒳.mem_chainOldΩ_succ_iff.2 (.inr ⟨X, hX, hp⟩)
  have hpow : C.L ^ sc z ≤ C.L ^ j := Nat.pow_le_pow_right C.L_pos hsc
  have hn : 28 * C.L ^ j ≤ C.L ^ n := (Nat.mul_le_mul_right _ hL).trans
    (by rw [← pow_succ']; exact Nat.pow_le_pow_right C.L_pos hj)
  have hpos := pow_pos C.L_pos j
  have hpi := Nat.pow_le_pow_right C.L_pos hin
  have hxz := dinf_triangle x y z
  have hxp : dinf x p ≤ 2 * C.L ^ i + 4 * C.L ^ j := by
    have hbc : dinf z (bc ℓ.toDomainSeq.toDomSeq z) < C.L ^ sc z := dinf_bc_lt _ z
    have := dinf_triangle z (bc ℓ.toDomainSeq.toDomSeq z) p
    have := dinf_triangle x z p
    omega
  refine ⟨mem_siteNbhd.2 ⟨p, (h𝒳 X hX).unionSites_sdiff_Ω_subset_componentInterior_two hj
    (mem_sdiff.2 ⟨(mem_inter.1 hp).1, (mem_sdiff.1 (mem_inter.1 hp).2).2⟩), by omega⟩, ?_,
    (h𝒳 X hX).mem_unionSites_of_dinf_stageCells_le_four_mul hz (by omega)⟩
  intro w hw
  rw [dinf_comm x w]
  by_cases hij : i ≤ j
  · have hwide : σ ≤ dinf w p := (h𝒳.distGE_chainNbhd_chainOldΩ w hw p
      ((old).Ω_anti (Nat.succ_le_succ hh) hp')).trans (Nat.sub_le _ _)
    have hdeep : C.M * C.L ^ j ≤ dinf w p :=
      (h𝒳.distGE_chainNbhd_chainOldΩ_of_lt hL (Nat.lt_succ_of_le hh) w hw p hp').trans
        (Nat.sub_le _ _)
    have hM : 28 ≤ C.M := hL.trans
      (Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _)
    have := Nat.mul_le_mul_right (C.L ^ j) hM
    have := Nat.pow_le_pow_right C.L_pos hij
    have := dinf_triangle w x p
    omega
  have hhi : hₛ < i := by omega
  obtain ⟨q, hq, hcell⟩ := hq
  have hwide : σ ≤ dinf w q := (h𝒳.distGE_chainNbhd_chainOldΩ w hw q
    ((old).Ω_anti hhi hq)).trans (Nat.sub_le _ _)
  have hdeep := (h𝒳.distGE_chainNbhd_chainOldΩ_of_lt hL hhi w hw q hq).trans (Nat.sub_le _ _)
  have hpow' : 28 * C.L ^ i ≤ C.M * C.L ^ (i - 1) := by
    calc
      _ ≤ C.L * C.L ^ i := Nat.mul_le_mul_right _ hL
      _ = C.L ^ 2 * C.L ^ (i - 1) := by rw [← pow_succ', ← pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right C.L_pos
        (by have := C.eM₂_add_two_le; omega))
  have := dinf_triangle w x q
  omega

omit [NeZero N] in
/-- If a block of an exceptional bond meets the stage support, the stage
estimates apply on both blocks. At scales above the witnessing stage,
use separation of the old layer itself from the hole. -/
theorem IsThirdExponentBond.stage_cells (H : h𝒳.IsThirdExponentBond hL χ i hi b)
    (hX : X ∈ 𝒳) {y z : Site C.size}
    (hz : z ∈ ℓ.stageCells P.toOperationParams X)
    (hy : dinf y z ≤ 2 * C.L ^ sc z) (hy' : y ∈ C.bondCells hi b)
    (hx : x ∈ C.bondCells hi b) :
    x ∈ siteNbhd (ℓ.componentInterior X 2) (3 * C.L ^ n) ∧
    (∀ w ∈ hole, σ ≤ 2 * dinf x w) ∧ x ∈ (C.pi n ℓ.ord_le).unionSites X := by
  refine stage_region_of_dinf_le (h𝒳 := h𝒳) (hL := hL) (i := i) hX hz hy
    (DomainSeq.le_of_mem_layerBonds (D := ℓ.toDomainSeq)
      (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) H.1)
    (Scales.dinf_le_two_mul_of_mem_bondCells hx hy') ?_
  rcases ((DomainSeq.mem_layerBonds _).1 H.mem_old_layer).1 with h | h
  · exact ⟨_, h, Scales.dinf_le_two_mul_of_mem_bondCells hx (C.centre_mem_bondCells_left hi b)⟩
  exact ⟨_, h, Scales.dinf_le_two_mul_of_mem_bondCells hx (C.centre_mem_bondCells_right hi b)⟩

variable {KE ϑbox δn δmax qE ωh K : ℝ} {δ' : ℕ → ℝ}
  {ω : Finset (C.pi n ℓ.ord_le).Idx → ℝ}
  {DX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {dj : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℕ → ℝ}
  {eX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "bounds" => IsThirdRowComparison.exists_stage_average
  (CubeTestParams.hr (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)))
  (CubeTestParams.hG (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))) C.L
local notation "radius" => Exists.choose bounds
local notation "coeff" => Exists.choose (And.right (Exists.choose_spec bounds))
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "rows" => Scales.complexAverages (CubeSystem.toScales C) c₁
local notation "stage" X:arg => IsStageFrameBounds h𝒳 hL 𝔫 aX k₂ kX eX KE
  (FlowNumbers.rate ν) ϑbox δn δmax δ' ω DX dj (GField.toConfig (ChainCentre.base Z)) X
local notation "r'" => ς * (C.spacing hₛ / C.spacing n) + sh + ωh + δn
local notation "sum₁" => ς + r' + qE

/-- The stage part of the majorant of `eq:third-smallness`. The hypotheses
on the frame and the error are needed on the two cells and the ends,
respectively, even when only one cell meets the cut-off. -/
theorem IsSecondOutput.third_stage_comparison (out₂ : output₂)
    (hsub : Y₁ ⊆ Y₂) (hn : hₛ < n) (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hm : 2 ≤ C.mT) (hU : IsReferenceField 𝔖₁ 𝔫.cubeTest.hG t U₁)
    (ht : 0 ≤ t) (ht' : t ≤ radius)
    (hmove : (1 + Cfl * ϑcol) * τ₀ + Cfl * ϑcol ≤ radius)
    (hb : b ∈ (𝔖₁).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖₁).Y)
    (H : h𝒳.IsThirdExponentBond hL χ i hi b)
    (hX : X ∈ 𝒳) (hcut : ∃ z ∈ C.bondCells hi b, χ X z ≠ 0)
    (hsupp : ∀ X ∈ 𝒳, ∀ y, χ X y ≠ 0 → X ⊆ Y₁ ∧
      ∃ z ∈ ℓ.stageCells P.toOperationParams X, dinf y z ≤ 2 * C.L ^ sc z)
    (hstage : X ⊆ Y₁ → stage X)
    (hframe : ∃ cX, (rows) i b.1 b.2 = C.complexAverages cX i b.1 b.2 ∧
        EqOnBondsIn (C.bondCells hi b) cX ((expMul (C.spacing 0 : ℂ) (aX X) W₂).gauge (kX X)))
    (hχ : ∀ x, χ X x ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ c ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X), aX X c.1 c.2 ∈ G.lieC)
    (he : ∀ x ∈ detB ℓ.toDomainSeq.toDomSeq, eX X x ∈ G.complexified)
    (hδ : 0 ≤ ν.rate) (hKE : 0 ≤ KE) (hD : ∀ x, 0 ≤ DX X x)
    (hd : ∀ x, ∀ j < n, 0 ≤ dj X x j) (hϑ : 0 ≤ ϑbox) (hς : ϑbox ≤ ς)
    (hn' : 0 ≤ δn) (hmax : 0 ≤ δmax) (hδ' : ∀ j < n, δ' j ≤ δmax)
    (hq : X ⊆ Y₁ → KE * (P.depth + 1) * (δn + δmax) + ω X ≤ qE)
    (hq₀ : 0 ≤ qE) (hs : KE * ς + qE ≤ radius) :
    IsThirdRowComparison G (max (coeff * (KE * ς + qE)) (KE * ς + qE))
      ((rows).transform (fun x ↦ ((h₁) x)⁻¹) i b.1 b.2) (C.complexAverages W₁ i b.1 b.2) := by
  obtain ⟨y, hy', hχy⟩ := hcut
  obtain ⟨hXY, z', hz, hd'⟩ := hsupp X hX y hχy
  have hz' (x) (hx : x ∈ C.bondCells hi b) := H.stage_cells hX hz hd' hy' hx
  have hcells := third_cells hc hb hy
  obtain ⟨cX, hV, hframe⟩ := hframe
  rw [Scales.complexAverages_of_le cX hi] at hV
  obtain ⟨A', hW, hA⟩ := third_prelink_move (Y₁ := Y₁) hsub out₂.collarFlow
    out₂.chainLink.isFlowArgument.isFlowSource.norm_le
  have hp := add_nonneg (mul_nonneg hKE (hϑ.trans hς)) hq₀
  refine (hstage hXY).comparison (F := F₁) (Y := Y₁) («d₂» := d₂) («V» := rows)
    («W₂» := W₂) (U := Z.base) hX H hm ht ht' hU.mem_regularFields
    (hcells.trans (𝔖₁).Y_subset_X) (hW.mono hcells) ?_ hV hframe hz'
    (fun x _ ↦ hχ x) ?_ ?_ hp hs hp ?_ ?_
  · intro c hc
    obtain ⟨h, h'⟩ := hA c (bondsIn_mono hcells hc)
    exact ⟨h, h'.trans hmove⟩
  · exact fun c hc ↦ ha c (bondsIn_mono (fun x hx ↦ (hz' x hx).2.2) hc)
  · exact fun x _ ↦ stageFieldBound_le hn hKE hδ (hD x) (hd x) hϑ hς hn' hmax hδ' (hq hXY)
  · intro x hx X' hX' hx'
    obtain ⟨-, z'', hz'', hd''⟩ := hsupp X' hX' x hx'
    exact eq_of_mem_unionSites_of_mem_largeComponents
      (h𝒳 X' hX').mem_largeComponents (h𝒳 X hX).mem_largeComponents
      (H.stage_cells hX' hz'' hd'' hx hx).2.2 (hz' x hx).2.2
  intro x hx _
  have hdet : x ∈ detB ℓ.toDomainSeq.toDomSeq := by
    obtain ⟨hl, hr⟩ := ℓ.toDomainSeq.bc_centre_of_mem_layerBonds H.1
    rw [mem_detB_iff_bc_eq]
    exact hx.elim (fun h ↦ h.symm ▸ hl) (fun h ↦ h.symm ▸ hr)
  refine ⟨(show G.complexified ≤ G.complexified ⊔ G.carrier from le_sup_left) (he x hdet), ?_⟩
  have hsc : (old).toDomSeq.sc x ≤ n :=
    DomainSeq.sc_le_of_notMem fun h ↦
      absurd ((chainOldΩ_of_gt n.lt_succ_self).subset h) (notMem_empty _)
  have hu : (old).spacingAt x / C.spacing n ≤ 1 :=
    (div_le_one (C.spacing_pos n)).2 (C.spacing_monotone hsc)
  have hh : Real.exp (-(1 / 2) * ν.rate * DX X x) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hδ) (hD x))
  have hu' := (mul_le_of_le_one_left (Real.exp_pos _).le hu).trans hh
  have hv := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hϑ hu').trans hς) hKE
  have hpos : 0 ≤ KE * (P.depth * δn + δmax) := by positivity
  linarith only [hv, hpos, hq hXY]

local notation "Vn" => Scales.complexAverages (CubeSystem.toScales C) (ChainArguments.config A) n
local notation "V₀" => boxPairReferenceAt ℓ P X 𝔫 (R X) s (z X) Vn
local notation "boxRadius" => IsSmallOld.exists_boxPairReferenceAt_mem_sup G C.L
local notation "avgBounds" => IsThirdRowComparison.exists_surface G C.L
local notation "avgCoeff" => Exists.choose (And.right (Exists.choose_spec avgBounds))
local notation "q₂" => C.spacing hₛ / C.spacing n * (C₂₈ * ς)

variable (h𝒳 hL 𝔫 R s z A ϑbox δn X) in
/-- The last-stage input to the box calculation. It identifies the label
datum with the recursive datum, and specifies the range of the box chart.
`IsSecondOutput` concerns the cut data and has no such identification. -/
def HasThirdBoxData (hX : X ∈ 𝒳) : Prop :=
  (h𝒳 X hX).BoxPairProperty hL 𝔫 (R X) s (z X) Vn ϑbox ∧
  (∀ c ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X), (Vn) c.1 c.2 ∈ G.complexified ⊔ G.carrier) ∧
  ∃ (Z' : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG)
    (A' : StageForms N C n P.toOperationParams) (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat)
    (F : ComplexData N C.toScales),
    A.labelData X = (h𝒳 X hX).pairLabelData hL 𝔫 Z'
      ((h𝒳 X hX).lastStageData hL 𝔫 Vn V₀ B' F) A' 0 ∧
    ∀ i hi, i < n → ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi, B' i b ∈ G.lieC ∧ ‖B' i b‖ ≤ δn

/-- All the exceptional rows of the third link. Two far ends cost only
`2 (ϑbox aᵢ / aₙ + δn)`. A crossing adds the surface cost to the maximum.
Two near ends use the surface estimate alone. A stage cut-off on either
block takes precedence over all three box cases. -/
theorem IsSecondOutput.third_comparisons (out₂ : output₂)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂)
    (hsub : Y₁ ⊆ Y₂) (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (hn : hₛ < n) (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hm : 2 ≤ C.mT) (hU : IsReferenceField 𝔖₁ 𝔫.cubeTest.hG t U₁)
    (ht : 0 ≤ t) (ht' : t ≤ radius)
    (hmove : (1 + Cfl * ϑcol) * τ₀ + Cfl * ϑcol ≤ radius)
    (hbox : ∀ X, ∀ hX : X ∈ 𝒳, X ⊆ Y₁ → HasThirdBoxData h𝒳 hL 𝔫 A R s z X ϑbox δn hX)
    (hbox' : ϑbox ≤ (boxRadius).choose) (hdn : δn ≤ 1 / 2)
    (hloc : (loc).HasCollar supp) (ha₀ : 0 ≤ ν.a₀v) (hz : 0 ≤ Z.bound)
    (hp : Z.HasSmallPolydisc ν.a₀v (thirdAverageRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L))
    (hdef : (loc).IsMinimiserAtDefined 𝔫.cubeTest.hG supp ν.a₀v Z₁ V)
    (hs : (𝔖₁).Y ⊆ supp) (hWp : (𝔖₂).Y ⊆ Wp) (hc₂ : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (hh : h = ℓ.secondPairTransform P 𝒳 𝔫 R s z v A k₃)
    (hk : ∀ y, k₂ y = h (bc (𝔖₂).D'.toDomSeq y) * υ (bc (𝔖₂).D'.toDomSeq y) * (g₂ y)⁻¹)
    (hv : ∀ x, v x ∈ G.carrier) (hGc : G.carrier ≤ G.complexified)
    (hg : 0 ≤ cg) (hcol : 0 ≤ ϑcol) (hsmall : cg * ϑcol ≤ 1 / 4)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β ε cr H₁ H₂ D) (hD : D.third = c₁)
    (hχ₂ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n D₂ χ₂)
    (hδ : 0 ≤ ν.rate) (hC : 0 ≤ Cfl) (hsh₀ : 0 ≤ sh) (hβ : β ≤ 1)
    (hsh : ∀ z ∈ (𝔖₁).Y, z ∈ siteNbhd hole (10 * C.L ^ mc * C.L ^ hₛ) → S₂ z ≤ sh)
    (he : ε ≤ 1 / 131072) (htp : 512 * ε ≤ p) (hp₀ : 0 ≤ p) (hgp : cg * sh ≤ p)
    (hq₂ : 0 ≤ q₂) (h₂ : 2 * (2 * ((1 + Cfl) * sh) + q₂) ≤ p)
    (hps : p ≤ 1 / 1024) (havg : 10 * p ≤ (avgBounds).choose)
    (hsupp : ∀ X ∈ 𝒳, ∀ y, χ X y ≠ 0 → X ⊆ Y₁ ∧
      ∃ z ∈ ℓ.stageCells P.toOperationParams X, dinf y z ≤ 2 * C.L ^ sc z)
    (hstage : ∀ X ∈ 𝒳, X ⊆ Y₁ → stage X)
    (hframe : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      b ∈ ℓ.toDomainSeq.layerBonds i hi → ∀ X ∈ 𝒳, (∃ z ∈ C.bondCells hi b, χ X z ≠ 0) →
      ∃ cX, (rows) i b.1 b.2 = C.complexAverages cX i b.1 b.2 ∧
        EqOnBondsIn (C.bondCells hi b) cX ((expMul (C.spacing 0 : ℂ) (aX X) W₂).gauge (kX X)))
    (hχ : ∀ X ∈ 𝒳, ∀ x, χ X x ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ X ∈ 𝒳, ∀ c ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X), aX X c.1 c.2 ∈ G.lieC)
    (herr : ∀ X ∈ 𝒳, ∀ x ∈ detB ℓ.toDomainSeq.toDomSeq, eX X x ∈ G.complexified)
    (hKE : 0 ≤ KE) (hdist : ∀ X ∈ 𝒳, ∀ x, 0 ≤ DX X x)
    (hdj : ∀ X ∈ 𝒳, ∀ x, ∀ j < n, 0 ≤ dj X x j) (hϑ : 0 ≤ ϑbox) (hς : ϑbox ≤ ς)
    (hn' : 0 ≤ δn) (hmax : 0 ≤ δmax) (hδ' : ∀ j < n, δ' j ≤ δmax)
    (hq : ∀ X ∈ 𝒳, X ⊆ Y₁ → KE * (P.depth + 1) * (δn + δmax) + ω X ≤ qE)
    (hq₀ : 0 ≤ qE) (hω : 0 ≤ ωh) (hst : KE * ς + qE ≤ radius)
    (hK : 2 ≤ K) (hK' : coeff * (KE + 1) ≤ K) (hKp : avgCoeff * (10 * p) ≤ K * r') :
    ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      h𝒳.IsThirdExponentBond hL χ i hi b → ∃ t ≤ K * (sum₁),
        IsThirdRowComparison G t ((rows).transform (fun x ↦ ((h₁) x)⁻¹) i b.1 b.2)
          (C.complexAverages W₁ i b.1 b.2) := by
  have hs₀ := hϑ.trans hς
  have hdiv := div_nonneg (C.spacing_pos hₛ).le (C.spacing_pos n).le
  have hr : δn ≤ r' := by linarith only [hsh₀, hω, mul_nonneg hs₀ hdiv]
  have hr₀ := hn'.trans hr
  have hsum : 0 ≤ sum₁ := by positivity
  have hK₀ : 0 ≤ K := by linarith only [hK]
  have hav := hKp.trans (mul_le_mul_of_nonneg_left
    (show r' ≤ sum₁ by linarith only [hs₀, hq₀]) hK₀)
  intro i hi b hb hy H
  rcases H.box_or_stage (𝔫 := 𝔫) with ⟨X, hX, hcut⟩ | ⟨hzero, hin, ⟨X, hX, hx⟩, hends⟩
  · refine ⟨_, ?_, out₂.third_stage_comparison hsub hn hc hm hU ht ht' hmove hb hy H hX hcut
      hsupp (hstage X hX) (hframe i hi b hb hy H.1 X hX hcut) (hχ X hX) (ha X hX) (herr X hX)
      hδ hKE (hdist X hX) (hdj X hX) hϑ hς hn' hmax hδ' (hq X hX) hq₀ hst⟩
    have hcf := (bounds).choose_spec.2.choose_spec.1
    have hle : KE * ς + qE ≤ (KE + 1) * (sum₁) := by
      linarith only [hs₀, hr₀, mul_nonneg hKE hr₀, mul_nonneg hKE hq₀]
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ coeff by linarith only [hcf])
    rw [← mul_assoc] at hmul
    have hfinal := hmul.trans (mul_le_mul_of_nonneg_right hK' hsum)
    exact max_le hfinal ((le_mul_of_one_le_left (by positivity) hcf).trans hfinal)
  by_cases hf : (C.cells i hi).centre b.2 ∉ near₉ ∨
      (C.cells i hi).centre (b.2 + unit _ b.1) ∉ near₉
  · have hI' := bondsMeeting_componentInterior_two_subset hin.le
      ((h𝒳 X hX).boxBonds_subset_bondsMeeting_componentInterior_two hL hx)
    have hU' := Scales.bondsWithin_mono (componentInterior_subset X) hI'
    have hXY := hY.subset_of_nonempty_inter.subset_of_mem_unionSites hX
      (Scales.mem_bondsWithin.1 hU').1 (mem_sdiff.1 (Scales.mem_bondsWithin.1 hy).1).1
    obtain ⟨hpair, hW, Z', A', B', F, hlab, hB⟩ := hbox X hX hXY
    obtain ⟨hmem, hnorm⟩ := hB i hi hin b hx
    have hfar : ∃ d : ℝ, 0 ≤ d ∧ d ≤ p ∧
        ((C.cells i hi).centre b.2 ∈ near₉ ∨ (C.cells i hi).centre (b.2 + unit _ b.1) ∈ near₉ →
          7 * ε ≤ d ∧ cg * sh ≤ d) ∧
        ((C.cells i hi).centre b.2 ∉ near₉ → (C.cells i hi).centre (b.2 + unit _ b.1) ∉ near₉ →
          d = 0) := by
      rcases hends with ⟨hl, hr⟩ | ⟨-, hend⟩
      · exact ⟨0, le_rfl, hp₀, fun h ↦ (h.elim hl hr).elim, fun _ _ ↦ rfl⟩
      exact ⟨p, hp₀, le_rfl, fun _ ↦ ⟨by linarith only [htp, hp₀], hgp⟩, by tauto⟩
    obtain ⟨d, hd, hdp, hcross, -⟩ := hfar
    refine ⟨_, ?_, H.comparison_box_far (hX := hX) (kX := kX) (aX := aX) out₂ hY h₁₂ hin hx
      hzero hf hlab hmem hnorm hdn hpair hbox' hW hloc ha₀ hz hp hdef hs hWp hc₂ hb hy hh hk hv
      hGc hg hcol hsmall hI (by linarith only [he]) hδ hsh₀ hsh hd
      (by linarith only [hdp, hps]) hcross⟩
    refine max_le ?_ (le_trans ?_ hav)
    · have hle := (mul_le_of_le_one_right hϑ
        ((div_le_one (C.spacing_pos n)).2 (C.spacing_monotone hin.le))).trans hς
      exact mul_le_mul hK (by linarith only [hle, hr, hq₀])
        (by have := C.spacing_pos i; have := C.spacing_pos n; positivity) hK₀
    · have hcf := (avgBounds).choose_spec.2.choose_spec.1
      exact (show 6 * d ≤ 10 * p by linarith only [hdp, hp₀]).trans
        (le_mul_of_one_le_left (by positivity) hcf)
  push Not at hf
  have hi' : i ≤ hₛ := by
    exact le_of_not_gt fun h ↦ H.notMem_of_oldOrder_lt (𝔫 := 𝔫) h
      (C.centre_mem_bondCells_left hi b) hf.1
  exact ⟨_, hav, IsThirdExponentBond.comparison_box_near (aX := aX) (kX := kX) out₂
    hY.subset_of_nonempty_inter hY₂.subset_of_nonempty_inter hsub hc hb hy hi' hf.1 hf.2
    hI hD hv hχ₂ hδ hC hsh₀ hβ hsh he htp hp₀ hq₂ h₂ hps havg⟩

local notation "𝔪₂" => secondBound h𝒳 hL 𝔫 ν Y₂ Y₃ Z Cfl Cl e 𝔄 (ChainArguments.form₃ A) J₂
local notation "𝔖₃" => firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)
local notation "ref₂" => secondReference h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃ h₀ v

local notation "variation" => DomainSeq.exists_norm_gauge_mul_inv_sub_one_le G (Scales.L
  (CubeSystem.toScales C))

variable {M : LinkMaps N C.toScales G} {g₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {Zc : MinimiserCentre G C.toScales} {K₀ κ e₃ κχ tΛ ϑ₅ Hmax m₂ : ℝ}

local notation "V₁" => GField.toConfig (SupportField.extend 1 U₁)
local notation "u₁" => thirdTransformAt ℓ P 𝒳 mc (ThirdSurfaceFields.gauge F₁) v χ kX k₂
local notation "ref₁" => thirdReference h𝒳 hL ref₂ v
local notation "r₀" => ς * (C.spacing hₛ / C.spacing n) + ωh + δn
local notation "B₁" => FlowBase.mk (FlowBase.config B) (FlowBase.form B) g₁
local notation "J₁" => thirdData h𝒳 hL 𝔫 F₁ K₂ d₂ χ aX u₁ rows B₁ y₂ (ChainArguments.form₁ A) k₂
local notation "H" => AdF1 (fun x ↦ (k₂ x)⁻¹) (ChainArguments.form₁ A)
local notation "size₁" => (1 + 3 * (68 * K)) * ϑ₅

/-- Assembly for the site gauge from the data of the layers. There is no
input comparison bound, boundary row equality or error estimate on the
refinement. The frame identity, the unchanged layers and the chart of
the outer move are separate from the numerical stage bounds. -/
theorem IsSecondOutput.third_configuration_of_layer_data (H₂out : output₂)
    (hY : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂)
    (h1 : 1 ≤ hₛ) (hn : hₛ < n) (hM : 2 ≤ 𝔫.toBoundaryParams.M₁)
    (hsub : Y₁ ⊆ Y₂) (h₁₂ : (C.pi n ℓ.ord_le).enlargeSites 1 D₁ ⊆ D₂)
    (h₂₃ : (C.pi n ℓ.ord_le).enlargeSites 1 D₂ ⊆ D₃)
    (hδ : 0 ≤ ν.rate) (hC : Real.exp (8 * C.L * ν.rate) ≤ Cfl) (hCl : 0 ≤ Cl) (he : 0 ≤ e)
    (hχ₂ : (𝔖₂).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n D₂ χ₂)
    (hI : ℓ.IsThirdPairInside P 𝒳 Y₁ G β ε cr H₁ H₂ D) (hD : D.third = c₁)
    (hsh : ∀ x ∈ (𝔖₁).Y, x ∈ siteNbhd hole (10 * C.L ^ mc * C.L ^ hₛ) → S₂ x ≤ sh)
    (h₂in : h𝒳.IsSecondArgument hL 𝔫 R s ν Y₃ Y₂ z Zr Z t τ₀ tΛ ϑbox e₃ ς B g₀ 𝔄 A k₃)
    (hsub' : Y₂ ⊆ Y₃)
    (hF : ℓ.IsSecondBoxes P 𝒳 Y₂ ((1 + ν.βd) / 2) tΛ Z.base.toConfig h₀ v A₀)
    (hbase : IsBaseRep 𝔖₃ 𝔫.cubeTest.hG ν.βd τ₀ ((U₃).extend 1).toConfig B.form B.config)
    (hβ₀ : 0 < β) (hβd : β ≤ ν.βd) (hd' : ν.βd ≤ 1)
    (ht₀ : 0 ≤ t) (he₃ : 0 ≤ e₃) (hτ₀ : 0 ≤ τ₀) (htΛ : 0 ≤ tΛ) (hϑ : 0 ≤ ϑbox)
    (hcβ : 0 ≤ Cβ β) (hc₂₈ : 0 ≤ C₂₈) (hω : 0 ≤ ωh) (hδn : 0 ≤ δn) (hsh₀ : 0 ≤ sh)
    (heps : ε ≤ κ * r₀) (hκ : 7 * κ ≤ K₀) (hcoeff : 1 + Cfl + Cβ β + 1200 * (C₂₈ + 1) ≤ K₀)
    (hsize : K₀ * ϑ₅ ≤ 1 / 3100000)
    (hstageB : ∀ X ∈ 𝒳, X ⊆ Y₁ → IsStageFrameBounds h𝒳 hL 𝔫 aX k₂ kX eX KE ν.rate
      ϑbox δn δmax δ' ω DX dj Z.base.toConfig X)
    (hdiff : ∀ X ∈ 𝒳, ∀ x μ, ℓ.toDomainSeq.spacingAt x *
      |(C.spacing 0)⁻¹ * (χ X (x + unit _ μ) - χ X x)| ≤ κχ)
    (hKE : 0 ≤ KE) (hdist : ∀ X ∈ 𝒳, ∀ x, 0 ≤ DX X x)
    (hdj : ∀ X ∈ 𝒳, ∀ x, ∀ j < n, 0 ≤ dj X x j)
    (hmax : 0 ≤ δmax) (hδ' : ∀ j < n, δ' j ≤ δmax)
    (hqE : ∀ X ∈ 𝒳, X ⊆ Y₁ → KE * (P.depth + 1) * (δn + δmax) + ω X ≤ qE)
    (hκχ : 0 ≤ κχ) (hKK : 451800 * K₀ ≤ 68 * K) (hKK' : (1 + κχ) * (KE + 1) ≤ 68 * K)
    (hsupp : ∀ X ∈ 𝒳, ∀ y, χ X y ≠ 0 → X ⊆ Y₁ ∧
      ∃ z ∈ ℓ.stageCells P.toOperationParams X, dinf y z ≤ 2 * C.L ^ sc z)
    (hone : ∀ X ∈ 𝒳, X ⊆ Y₁ → ∀ y, (∃ z ∈ ℓ.stageCells P.toOperationParams X,
      dinf y z ≤ C.L ^ sc z) → χ X y = 1)
    (hK : 2 ≤ K) (hς : 0 ≤ ς) (hm₂ : 0 ≤ m₂) (hq : 0 ≤ qE) (hH₀ : 0 ≤ Hmax)
    (hsmall : C.M * ς + m₂ + Hmax + r' + qE ≤ ϑ₅)
    (hlog : 68 * K * ϑ₅ ≤ (exists_bondRows_mem_lieC G).choose)
    (hs' : 68 * K * ϑ₅ ≤ 1 / 2048)
    (hsm : (𝔖₁).IsSmallLinkArgument n D₁ (thirdLinkArgument B₁ y₂ k₂ A.form₁))
    (ht : (2 + 4 * (68 * K)) * ϑ₅ ≤ ϑ) (hτ : τ₀ ≤ ϑ)
    (hcol : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hB : (𝔖₁).IsFlowBase 𝔫.cubeTest.hG ν U₁ M.centre τ₀ B₁)
    (hΨ : ∀ b ∈ bondsIn K₂,
      movedForm (C.spacing 0) (F₁).field (-(F₁).secondField d₂) b.1 b.2 ∈ G.lieC)
    (hkX : ∀ x ∈ (𝔖₁).X, k₂ x ∈ G.carrier ⊔ G.complexified)
    (hH : ∀ b ∈ bondsIn (𝔖₁).X, A.form₁ b.1 b.2 ∈ G.lieC)
    (hm : ∀ x ∈ (𝔖₁).plusSites, 𝔪₂ x ≤ m₂)
    (hboundary : ∀ x ∈ (𝔖₁).Y, (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate
      V₁ H x ≤ Hmax)
    (hAd : ∀ z ∈ (𝔖₁).Y, ∀ A, ‖Ad (k₂ z) A‖ ≤ 2 * ‖A‖)
    (hchart : ∀ i hi, ∀ b ∈ (𝔖₁).boundaryBonds n D₁ i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      ∀ x ∈ C.bondCells hi b, ℓ.toDomainSeq.MoveChartAt H W₂ x)
    (hplain : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      b ∈ ℓ.toDomainSeq.layerBonds i hi → b ∈ (old).layerBonds i hi →
      (i < n → ∀ X, ∀ hX : X ∈ 𝒳, b ∉ (h𝒳 X hX).boxBonds hL i hi) →
      (∀ X ∈ 𝒳, ∀ z ∈ C.bondCells hi b, χ X z = 0) →
      (rows) i b.1 b.2 = C.complexAverages c₂ i b.1 b.2)
    (hmaps : (𝔖₁).AreLinkMaps n D₁ 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ U₁ M)
    (hc : (𝔖₁).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf U₁ ref₁ Zc)
    (hmT : 2 ≤ C.mT) (hU : IsReferenceField 𝔖₁ 𝔫.cubeTest.hG t U₁)
    (ht' : t ≤ radius)
    (hmove : (1 + Cfl * ϑcol) * τ₀ + Cfl * ϑcol ≤ radius)
    (hbox : ∀ X, ∀ hX : X ∈ 𝒳, X ⊆ Y₁ → HasThirdBoxData h𝒳 hL 𝔫 A R s z X ϑbox δn hX)
    (hbox' : ϑbox ≤ (boxRadius).choose)
    (hloc : (loc).HasCollar supp) (ha₀ : 0 ≤ ν.a₀v) (hz : 0 ≤ Z.bound)
    (hp : Z.HasSmallPolydisc ν.a₀v (thirdAverageRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L))
    (hdef : (loc).IsMinimiserAtDefined 𝔫.cubeTest.hG supp ν.a₀v Z₁ V)
    (hsupp₁ : (𝔖₁).Y ⊆ supp) (hWp : (𝔖₂).Y ⊆ Wp) (hc₂ : (𝔖₂).D'.HasCollar (𝔖₂).Y)
    (hh : h = ℓ.secondPairTransform P 𝒳 𝔫 R s z v A k₃)
    (hk : ∀ y, k₂ y = h (bc (𝔖₂).D'.toDomSeq y) * υ (bc (𝔖₂).D'.toDomSeq y) * (g₂ y)⁻¹)
    (hframe : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      b ∈ ℓ.toDomainSeq.layerBonds i hi → ∀ X ∈ 𝒳, (∃ z ∈ C.bondCells hi b, χ X z ≠ 0) →
      ∃ cX, (rows) i b.1 b.2 = C.complexAverages cX i b.1 b.2 ∧
        EqOnBondsIn (C.bondCells hi b) cX ((expMul (C.spacing 0 : ℂ) (aX X) W₂).gauge (kX X)))
    (hχ : ∀ X ∈ 𝒳, ∀ x, χ X x ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ X ∈ 𝒳, ∀ c ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X), aX X c.1 c.2 ∈ G.lieC)
    (heX : ∀ X ∈ 𝒳, ∀ x ∈ detB ℓ.toDomainSeq.toDomSeq, eX X x ∈ G.complexified)
    (hc₃ : (𝔖₃).D'.HasCollar D₃)
    (hU₃ : IsReferenceField 𝔖₃ 𝔫.cubeTest.hG t U₃)
    (ht₃ : t ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L)
    (hax : ∀ y ∈ (𝔖₃).X, ∀ m < (𝔖₃).D.toDomSeq.sc y,
      (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG).chainStep 𝔫.cubeTest.hr
        ((U₃).extend 1) m y = 1)
    (hg₀ : ∀ y ∈ (𝔖₁).Y, ‖(g₀ y : Mat) - 1‖ ≤ ς)
    (hGc : G.carrier ≤ G.complexified)
    (hg : 0 ≤ cg) (hg' : cg ≤ K₀) (htcol : 0 ≤ ϑcol) (hgcol : cg * ϑcol ≤ 1 / 4)
    (hvar : tΛ ≤ (variation).choose) (hvar' : 4 * (variation).choose_spec.choose ≤ K)
    (hK' : coeff * (KE + 1) ≤ K) (hKp : avgCoeff * (10 * (512 * K₀)) ≤ K)
    (hst : K * ϑ₅ ≤ radius) (hsurf : K * ϑ₅ ≤ (avgBounds).choose)
    (hsize' : K * ϑ₅ ≤ 1 / 1024)
    (hres : EqOnBondsIn (𝔖₁).Y c₁ ((𝔖₁).D'.minimiserAt 𝔫.cubeTest.hG (𝔖₁).Y Zc rows)) :
    EqOnBondsIn (𝔖₁).Y c₁ ((expMul (C.spacing 0 : ℂ) (M.eval τ₀ size₁ J₁).field B.config).gauge
      (h𝒳.thirdGauge hL 𝔫 Y₁ M.move M.exponent M.factor M.gauge J₁ u₁)) ∧
    ∀ z ∈ (𝔖₁).Y,
      unitNorm V₁ (M.eval τ₀ size₁ J₁).field ((𝔖₁).D.spacingAt z) z ≤
        2 * Cfl * (𝔪₂ z + (𝔖₁).weightedUnitNorm ν.rate V₁ inner₁ z +
          Cl * (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate V₁ H z +
            (𝔖₁).dataNorm ν.rate (J₁).exponent z) := by
  have hCfl : 1 ≤ Cfl := (Real.one_le_exp_iff.2 (by positivity)).trans hC
  have hC₀ : 0 ≤ Cfl := by linarith only [hCfl]
  have hk₀ := hg.trans hg'
  have hscale := (le_mul_of_one_le_left (show 0 ≤ 10 * (512 * K₀) by positivity)
    (avgBounds).choose_spec.2.choose_spec.1).trans hKp
  have hK₀ : K₀ ≤ K := by linarith only [hscale, hk₀]
  have h₂₈ : 4 * C₂₈ ≤ K := by linarith only [hK₀, hcoeff, hcβ, hc₂₈, hC₀]
  have hcG : 4 * cg ≤ K := by linarith only [hg', hk₀, hscale]
  have hk₁ : 1 ≤ K := by linarith only [hK]
  have hρ := (div_pos (C.spacing_pos hₛ) (C.spacing_pos n)).le
  have hr : 0 ≤ r' := by positivity
  have hM₀ : (1 : ℝ) ≤ C.M := by exact_mod_cast (show 1 ≤ C.M from pow_pos C.L_pos _)
  have hsum : ς + r' + qE ≤ ϑ₅ := by
    linarith only [hsmall, mul_le_mul_of_nonneg_right hM₀ hς, hm₂, hH₀]
  have hdn : δn ≤ 1 / 2 := by
    have h₅ : 0 ≤ ϑ₅ := (show 0 ≤ sum₁ by positivity).trans hsum
    linarith only [hsum, hς, mul_nonneg hς hρ, hsh₀, hω, hq, hsize',
      le_mul_of_one_le_left h₅ hk₁]
  have h₃ := hY₂.isConn.nonempty.mono hsub'
  have hsz := h₂in.sizes_le h₃ ht₀ he₃
  have hϑς : ϑbox ≤ ς := by linarith only [hsz, hτ₀, htΛ]
  obtain ⟨-, he', -, hkr, h7, -⟩ := h₂in.third_surface_sizes h₃ ht₀ he₃ hτ₀ htΛ hϑ
    hC₀ hcβ hc₂₈ hω hδn hm₂ hsh₀ heps hκ hcoeff
    ((mul_le_mul_of_nonneg_left (by linarith only [hsum, hq]) hk₀).trans hsize)
  have hs : K * ϑ₅ ≤ 1 / 32 := by linarith only [hsize']
  refine H₂out.third_configuration_at hY hY₂ h1 hn hM hsub h₁₂ h₂₃ hδ hC hCl he hχ₂ hI hD hsh
    h₂in hsub' hF hbase hβ₀ hβd hd' ht₀ he₃ hτ₀ htΛ hϑ hcβ hc₂₈ hω hδn hsh₀ heps hκ hcoeff
    hsize hstageB (fun X hx x ↦ by rw [abs_of_nonneg (hχ X hx x).1]; exact (hχ X hx x).2)
    hdiff hKE hdist hdj hmax hδ' hqE hκχ hKK hKK' hsupp hone hk₁ hς hm₂ hq hH₀ hsmall hs
    hlog hs' hsm ht hτ hcol hB hΨ (fun X hx c hc _ ↦ ha X hx c hc) hkX hH hm hboundary ?_ hAd ?_ ?_
    hplain hmaps hc ?_ hres
  · let d := 512 * K₀ * (r')
    have hd : 0 ≤ d := by unfold d; positivity
    have hcost : avgCoeff * (10 * d) ≤ K * r' := by
      simpa only [d, mul_assoc] using mul_le_mul_of_nonneg_right hKp hr
    have hten : 10 * d ≤ K * ϑ₅ :=
      ((le_mul_of_one_le_left (by positivity) (avgBounds).choose_spec.2.choose_spec.1).trans
        hcost).trans (mul_le_mul_of_nonneg_left (by linarith only [hsum, hς, hq]) (hk₀.trans hK₀))
    refine H₂out.third_comparisons hY hY₂ hsub h₁₂ hn hcol hmT hU ht₀ ht' hmove hbox hbox' hdn
      hloc ha₀ hz hp hdef hsupp₁ hWp hc₂ hh hk hF.gauge_mem hGc hg htcol hgcol hI hD hχ₂ hδ hC₀
      hsh₀ (hβd.trans hd') hsh (by linarith only [he', hkr]) ?_ hd ?_ (by positivity) ?_
      (by linarith only [hten, hsize']) (hten.trans hsurf) hsupp hstageB hframe hχ ha heX hKE
      hdist hdj hϑ hϑς hδn hmax hδ' hqE hq hω ?_ hK hK' hcost
    · unfold d
      linarith only [he']
    · exact mul_le_mul (by linarith only [hg', hk₀])
        (by linarith only [mul_nonneg hς hρ, hω, hδn]) hsh₀ (by positivity)
    · have hq₂ : q₂ ≤ K₀ * (r') := by
        rw [show q₂ = C₂₈ * (ς * (C.spacing hₛ / C.spacing n)) by ring]
        exact mul_le_mul (by linarith only [hcoeff, hcβ, hC₀, hc₂₈])
          (by linarith only [hsh₀, hω, hδn]) (by positivity) hk₀
      have hsh' : (1 + Cfl) * sh ≤ K₀ * (r') :=
        mul_le_mul (by linarith only [hcoeff, hcβ, hc₂₈])
          (by linarith only [mul_nonneg hς hρ, hω, hδn]) hsh₀ hk₀
      unfold d
      linarith only [hq₂, hsh', mul_nonneg hk₀ hr]
    · have hle := (le_mul_of_one_le_left (show 0 ≤ KE + 1 by positivity)
        (bounds).choose_spec.2.choose_spec.1).trans hK'
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left hsum (hk₀.trans hK₀)).trans hst)
      linarith only [mul_le_mul_of_nonneg_right hle hς, hς, mul_nonneg (hk₀.trans hK₀) hr,
        le_mul_of_one_le_left hq hk₁]
  · exact fun i hi b hb hy ↦ ⟨third_boundary_average hY hcol hloc ha₀ hz hp hdef hsupp₁ hb hy,
      hchart i hi b hb hy⟩
  · intro i hi b hb hy hl hi' _ X hX hstage
    have hleft := C.centre_mem_bondCells_left hi b
    have hpl := stage_plateau hl hi' hstage hleft
    obtain ⟨z', hz', hd⟩ := hpl
    have hu := (stage_stencil (h𝒳 := h𝒳) (hL := hL) hX hz' (hd.trans (by omega))
      (by simp : dinf ((C.cells i hi).centre b.2) ((C.cells i hi).centre b.2) ≤ 3)).2.2
    have hXY := hY.subset_of_nonempty_inter.subset_of_mem_unionSites hX hu
      (mem_sdiff.1 (Scales.mem_bondsWithin.1 hy).1).1
    exact hframe i hi b hb hy hl X hX ⟨_, hleft,
      (hone X hX hXY _ ⟨z', hz', hd⟩).trans_ne one_ne_zero⟩
  have hle := (le_mul_of_one_le_left (show 0 ≤ KE + 1 by positivity)
    (bounds).choose_spec.2.choose_spec.1).trans hK'
  exact H₂out.third_error_at («a₂» := a₂) hY hY₂.subset_of_nonempty_inter hsub hsub' h₁₂ h₂₃
    hcol hc₂ hc₃ hU₃ ht₃ hax hF hh hk hg₀ hGc hδ hCfl hCl he htΛ hvar
    (by linarith only [hsz, hτ₀, hϑ]) hI hstageB (fun X hx y hy _ ↦ heX X hx y hy) hsupp
    hdist hqE hk₁ h₂₈ hcG hvar' hKE (by linarith only [hle])
    (h7.trans (mul_le_mul_of_nonneg_right hK₀ (by positivity))) hϑ hϑς hδn hmax hm₂ hr hq hH₀
    hsmall hs (fun z hz ↦ hm z ((𝔖₁).Y_subset_plusSites hz))

end Label.AreSmallOld

end CoreLean.WilsonLoop
