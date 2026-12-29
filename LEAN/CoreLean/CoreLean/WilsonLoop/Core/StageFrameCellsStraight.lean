module

public import CoreLean.WilsonLoop.Core.StageFrameCellsPair
public import CoreLean.WilsonLoop.Core.StageFrameReadyStage
public import CoreLean.WilsonLoop.Core.AxialAveragesCompare
public import CoreLean.WilsonLoop.Core.BoxTests
public import CoreLean.WilsonLoop.Core.OperationLocality
public import CoreLean.WilsonLoop.Core.ChainSecondMaps

/-!
# Straight continuation at the two stage boundaries

## Main statements

* `stageStraight_region` locates the two ends of each added row in a union
  of coarse cells at order `n` or `h`.
* `stageStraight_rows` reduces the comparison to bonds of those coarse cells.
* `Ready.stageGauge_near` propagates the gauge at the child determining points.
* `exists_stageCellsThreshold` fixes a joint threshold before the coupling.

## References

Core `lem:stage-frame` (b),(c), `cor:axial-straight`, `eq:link-smallness`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks IsSmallOld LocalisedSetting SupportField

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {𝔫 : StageNumbers C G}
  {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L} {hX : X ∈ 𝒳}
  {m i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

local notation "D" => IsSmallOld.stageLocalSeq (h𝒳 X hX) hL 𝔫 m
local notation "R" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX m
local notation "Y" => Label.stageFrameDomain ℓ P X m
local notation "hole" => Label.chainNbhd ℓ P 𝒳 2
local notation "ord" => OperationParams.oldOrder P n
local notation "Mc" => C.L ^ 𝔫.toBoundaryParams.eMc

private theorem stageStraight_top (hm : ord + m < n) (hR : P.depth + 2 ≤ C.R n)
    {x : Site C.size} (hx : x ∈ Y) {y : Site C.size}
    (hy : y ∈ (R).boundarySites n Y) (hd : dinf x y ≤ C.L ^ n) : x ∈ ℓ.Ω n := by
  by_contra h
  have hW : x ∈ ℓ.oldNbhd X (n - 1) 8 := by
    rw [← (h𝒳 X hX).unionSites_sdiff_Ω_eq_oldNbhd]
    exact mem_sdiff.2 ⟨stageFrameDomain_subset hx, h⟩
  have h₁ := (h𝒳 X hX).oldNbhd_subset_componentInterior_two (by omega : ord ≤ n - 1)
    (by omega) (by decide) hW
  obtain ⟨z, hz, hyz⟩ := mem_siteNbhd.1 (mem_inter.1 hy).2
  have h₂ := distGE_stageFrameDomain (P := P) ((Nat.sub_le ..).trans hR) x h₁ z hz
  have h₃ : (C.pi n ℓ.ord_le).side ≤ dinf x z := by
    rw [CubeSystem.pi_side]
    exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))).trans
      (h₂.trans (Nat.sub_le ..))
  have h₄ := 𝔫.toBoundaryParams.six_mul_add_one_mul_lt_of_pi_side_le hL h₃
  rw [add_mul, one_mul] at h₄
  have := dinf_triangle x y z
  omega

private theorem stageStraight_local (hm : ord + m < n) {j : ℕ} (hj : j ≤ n)
    {x : Site C.size} (hx : x ∈ Y) (ho : x ∈ ℓ.Ω j) :
    x ∈ (D).Ω j ∧ x ∈ (R).D.Ω j := by
  have hs := (h𝒳 X hX).Ω_subset_stageΩ m j ho
  refine ⟨((h𝒳 X hX).mem_stageLocalSeq_Ω hL 𝔫 hj).2 ⟨hs, ?_⟩, hs⟩
  refine CubeSystem.mem_minimalDomain_of_le_dinf (by omega : 11 ≤ C.L)
    𝔫.M₁_le 𝔫.eMc_add_two_le ℓ.ord_le (y := x) (fun z hz ↦ ?_) (by simp) hj
  have hside : (C.pi n ℓ.ord_le).side ≤ dinf z x := by
    by_contra! h
    have hm' : m ≤ P.depth + 1 := by unfold OperationParams.oldOrder at hm; omega
    exact hz (stageFrameDomain_subset (enlargeSites_stageFrameDomain_subset hm'
      ((C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2
        ⟨x, hx, by rw [mul_one]; exact h.le⟩))))
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_)
    (𝔫.toBoundaryParams.six_mul_add_one_mul_lt_of_pi_side_le hL hside)
  change 4 * Mc + 2 ≤ 6 * Mc + 1
  have := pow_pos C.L_pos 𝔫.toBoundaryParams.eMc
  omega

/-- Two coarse cells for `cor:axial-straight` on every added row of
`lem:stage-frame` (b). Both ends are in the *same* union, at order `n`
for the outer boundary and `h` beside the common hole. -/
theorem stageStraight_region (hm : ord + m < n) (hR : P.depth + 2 ≤ C.R n)
    (hb : b ∈ (R).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (R).Y)
    (hd : b ∉ (R).D.layerBonds i hi) :
    ∃ (j : ℕ) (hj : j ≤ C.k) (T : Finset (Site C.size)), i ≤ j ∧
      j = (if b ∈ (R).boundaryBonds n Y i hi then n else ord) ∧
      (C.cells j hj).IsUnion T ∧ T ⊆ (R).Y ∧ T ⊆ (D).Ω j ∩ (R).D.Ω j ∧
      b ∈ C.bondsWithin i hi T := by
  obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hy
  have hY : (C.cells n ℓ.ord_le).IsUnion Y :=
    (CubeGrid.isUnion_unionSites _).of_dvd (C.cells_side_dvd_pi ℓ.ord_le)
  by_cases h : b ∈ (R).boundaryBonds n Y i hi
  · have hΩ : (R).D'.Ω (n + 1) = ∅ := subset_empty.1 (((R).Ω_subset _).trans
      ((h𝒳.stageΩ_subset_chainOldΩ hX m _).trans_eq (chainOldΩ_of_gt n.lt_succ_self)))
    have hin := DomainSeq.le_of_mem_layerBonds hΩ hb
    refine ⟨n, ℓ.ord_le, Y ∩ ℓ.Ω n, hin, (ite_eq_left h).symm,
      hY.inter (ℓ.toDomainSeq.isUnion_cells ℓ.ord_le), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨hx, ho⟩ := mem_inter.1 hx
      refine mem_sdiff.2 ⟨hx, fun hh ↦ ?_⟩
      have h₁ := h𝒳.distGE_chainOldΩ_chainNbhd hL 𝔫.eMc_add_two_le
        (by omega : ord ≤ n - 1) x (by
          rw [Nat.sub_add_cancel (by omega)]
          exact h𝒳.Ω_subset_chainOldΩ _ ho) x hh
      simp only [dinf_self] at h₁
      omega
    · intro x hx
      exact mem_inter.2 (stageStraight_local hm le_rfl (mem_inter.1 hx).1 (mem_inter.1 hx).2)
    have hdist := ((C.cells i hi).dinf_centre_add_unit_le b.2 b.1).trans
      (Nat.pow_le_pow_right C.L_pos hin)
    refine Scales.mem_bondsWithin.2 ⟨mem_inter.2 ⟨(mem_sdiff.1 hx).1, ?_⟩,
      mem_inter.2 ⟨(mem_sdiff.1 hy).1, ?_⟩⟩
    · rcases Scales.mem_bondsMeeting.1 (mem_inter.1 h).2 with h | h
      · exact stageStraight_top hm hR (mem_sdiff.1 hx).1 h (by simp)
      exact stageStraight_top hm hR (mem_sdiff.1 hx).1 h hdist
    rcases Scales.mem_bondsMeeting.1 (mem_inter.1 h).2 with h | h
    · exact stageStraight_top hm hR (mem_sdiff.1 hy).1 h ((dinf_comm ..).trans_le hdist)
    exact stageStraight_top hm hR (mem_sdiff.1 hy).1 h (by simp)
  obtain ⟨hi₀, hcut⟩ := stageFrame_hole_cells hb (Scales.mem_bondsWithin.2 ⟨hx, hy⟩) h hd
  have hn := (h𝒳 X hX).oldOrder_lt
  have hu (l : ℕ) := Label.isUnion_cells_oldNbhd_oldOrder (ℓ := ℓ) (X := X) P l
  refine ⟨ord, hn.le.trans ℓ.ord_le, Y ∩ (ℓ.oldNbhd X ord 3 \ ℓ.oldNbhd X ord 2), hi₀.le,
    (ite_eq_right h).symm, (hY.of_dvd (C.cells_side_dvd_cells _ ℓ.ord_le hn.le)).inter
      ((hu 3).sdiff (hu 2)), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx, hw⟩ := mem_inter.1 hx
    exact mem_sdiff.2 ⟨hx, fun hw' ↦ (mem_sdiff.1 hw).2
      ((h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by decide) (stageFrameDomain_subset hx)).1 hw')⟩
  · intro x hx
    obtain ⟨hx, hw⟩ := mem_inter.1 hx
    exact mem_inter.2 (stageStraight_local hm hn.le hx
      ((h𝒳 X hX).mem_Ω_oldOrder_of_notMem_oldNbhd (stageFrameDomain_subset hx)
        (fun hw' ↦ (mem_sdiff.1 hw).2 (oldNbhd_mono (by decide) hw'))))
  have hmem {x} (hx : x ∈ (R).Y) (hc : x ∈ C.bondCells hi b) :
      x ∈ Y ∩ (ℓ.oldNbhd X ord 3 \ ℓ.oldNbhd X ord 2) := by
    obtain ⟨hx, hw⟩ := mem_sdiff.1 hx
    have hx' := stageFrameDomain_subset hx
    have hw' := h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by decide : 2 ≤ 10) hx'
    refine mem_inter.2 ⟨hx, mem_sdiff.2 ⟨?_, mt hw'.2 hw⟩⟩
    obtain ⟨z, hz, hxz⟩ := mem_siteNbhd.1 (hcut hc)
    apply (h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by decide : 3 ≤ 10) hx').1
    obtain ⟨X', hX', hz⟩ := mem_chainNbhd.1 hz
    refine mem_chainNbhd.2 ⟨X', hX', ?_⟩
    by_contra hn'
    have hd := distGE_oldNbhd hn 2 1 z hz x (mem_compl.2 hn')
    rw [one_mul, dinf_comm] at hd
    have hside : (C.pi (ord + 1) (hn.trans_le ℓ.ord_le)).side ≤
        C.M * C.R (ord + 1) * C.L ^ (ord + 1) := by
      rw [CubeSystem.pi_side]
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
    have hh := 𝔫.toBoundaryParams.six_mul_add_one_mul_lt_of_pi_side_le hL hside
    refine (not_lt.mpr hxz) ((lt_of_le_of_lt ?_ hh).trans_le (hd.trans (Nat.sub_le ..)))
    gcongr <;> exact Nat.le_succ _
  exact Scales.mem_bondsWithin.2 ⟨hmem hx (C.centre_mem_bondCells_left hi b),
    hmem hy (C.centre_mem_bondCells_right hi b)⟩

open AverageHolo SequenceIndex RetainedVariational

variable [NeZero N] [CompactSpace G.carrier]
  {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {a β d : ℝ} {U : GField G C.size}
  {g : Site C.size → G.carrier} {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L eMc : ℕ} {K : MinimiserConstants G r L}

local notation "W" => Label.componentSupport ℓ X
local notation "𝔱" => TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG
local notation "F" => SupportField.extend (Z.field m) (SupportField.restrict W (Z.field m))
local notation "V" => SupportField.extend 1 (SupportField.restrict (LocalisedSetting.X R) U)
local notation "avg" => fieldAverage C.toScales 𝔫.cubeTest.hr
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The two straight rows for the real centre and the axial comparison
field. The remaining discrepancy is tested only on coarse bonds of the
outer strip or the annulus about the hole, before straight continuation. -/
theorem stageStraight_rows (hm : ord + m < n) (hR : P.depth + 2 ≤ C.R n)
    (hb : b ∈ (R).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (R).Y)
    (hd : b ∉ (R).D.layerBonds i hi)
    (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (hZ : (D).IsRegularCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG W 𝔫.cubeTest.a₀v
      𝔫.cubeTest.a₁v ((h𝒳 X hX).stageCentre hL 𝔫 Z m))
    (ha : 0 ≤ a) (ha' : a ≤ 𝔫.cubeTest.a₁v) (hα : 0 ≤ K.B₃ * a)
    (hA : IsRegularData 𝔫.cubeTest.hr D W ((h𝒳 X hX).stageCentre hL 𝔫 Z m).data a)
    (hg : ∀ x ∈ (R).Y, ∀ l < (D).toDomSeq.sc x, ∀ hl : l + 1 ≤ C.k,
      g ((C.cells (l + 1) hl).centre ((C.cells (l + 1) hl).cubeOf x)) =
      g ((C.cells l (by omega)).centre ((C.cells l (by omega)).cubeOf x)))
    (hβ : 0 ≤ β) (hU : IsReferenceField R 𝔫.cubeTest.hG β (SupportField.restrict (R).X U))
    (hax : ∀ x ∈ (R).Y, ∀ l < (R).D.toDomSeq.sc x,
      (𝔱).chainStep 𝔫.cubeTest.hr V l x = 1)
    (hd₀ : 0 ≤ d) (hcoarse : ∀ (j : ℕ) (hj : j ≤ C.k),
      j = (if b ∈ (R).boundaryBonds n Y i hi then n else ord) →
      ∀ c ∈ bondsIn (n := C.cellNum j) ((C.cells j hj).pointsIn ((R).Y ∩ (D).Ω j ∩ (R).D.Ω j)),
        bondDeviation (avg j hj ((F).gauge g⁻¹)) (avg j hj V) c ≤ ENNReal.ofReal d) :
    ∃ v w : G.carrier,
      HasStraightRow 𝔫.cubeTest.hr 𝔫.cubeTest.hG ((F).gauge g⁻¹) (K.B₃ * a) i hi b v ∧
      HasStraightRow 𝔫.cubeTest.hr 𝔫.cubeTest.hG V β i hi b w ∧
      ‖((v : (Mat)ˣ) : Mat) - ((w : (Mat)ˣ) : Mat)‖ ≤ d := by
  obtain ⟨j, hj, T, hij, he, hT, hs, hΩ, hbT⟩ := stageStraight_region hm hR hb hy hd
  obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hbT
  have hw : T ⊆ W := hs.trans (h𝒳.stageFrameSupport_subset_componentSupport hX)
  have hM := (h𝔫.minimiserHyp_stageLocalSeq (h𝒳 X hX) hL m).toMinimiserUniquenessHyp
  have hreg := hM.axialMinimiser_mem_regularFields 𝔱 ha ha' hA
  have hchain := hM.isAxialGaugeOn_axialMinimiser 𝔱 hZ.isRegularData
  rw [← hZ.restrict_field] at hreg hchain
  have hdiff : ∀ c ∈ bondsIn (n := C.cellNum j) ((C.cells j hj).pointsIn T),
      bondDeviation (avg j hj ((F).gauge g⁻¹)) (avg j hj V) c ≤ ENNReal.ofReal d := by
    have ht : T ⊆ (R).Y ∩ (D).Ω j ∩ (R).D.Ω j :=
      subset_inter (subset_inter hs (hΩ.trans inter_subset_left)) (hΩ.trans inter_subset_right)
    exact fun c hc ↦ hcoarse j hj he c (bondsIn_mono (n := C.cellNum j)
      (CubeGrid.pointsIn_mono (c := C.cells j hj) ht) hc)
  have hbd := bondDeviation_fieldAverage_straightExt_le (c := b) 𝔫.cubeTest.hr hij hj hT
    hdiff hx hy
  refine ⟨_, _, ⟨j, hj, T, .mean, avg j hj ((F).gauge g⁻¹), hij, hT, hx, hy,
      ?_, ?_, EqOnBondsIn.refl _ _, rfl⟩,
    ⟨j, hj, T, .mean, avg j hj V, hij, hT, hx, hy, ?_, ?_, EqOnBondsIn.refl _ _, rfl⟩,
    (bondDeviation_le_ofReal_iff_norm_sub_le hd₀).1 hbd⟩
  · intro x μ ρ hp
    rw [plaqDev_gauge]
    exact plaqDev_extend_le_of_mem_regularFields D 𝔫.cubeTest.hG hα hreg (Z.field m) hj
      (hp.trans (subset_inter hw (hΩ.trans inter_subset_left)))
  · intro x hx l hl
    have hsc := hl.trans_le (((D).toDomSeq.mem_iff x j).1
      ((D).mem_toDomSeq_Ω.2 (mem_inter.1 (hΩ hx)).1))
    have hk : l + 1 ≤ C.k := hl.trans_le hj
    change (𝔱).chainStep _ _ _ _ = 1
    rw [TransportRule.chainStep_gauge _ _ _ _ hk x, Pi.inv_apply, Pi.inv_apply,
      hg x (hs hx) l hsc hk]
    have hc : (𝔱).chainStep 𝔫.cubeTest.hr F l x = 1 := by
      refine (TransportRule.chainStep_congr _ _ hk
        (hT.of_dvd (C.cells_side_dvd_cells hk hj hl)) ?_ hx).trans (hchain x l hsc)
      intro μ y hy hy'
      have hb : (μ, y) ∈ bondsIn W := mem_bondsIn.2 ⟨hw hy, hw hy'⟩
      rw [extend_of_mem _ _ hb, extend_of_mem _ _ hb]
      rfl
    rw [hc, mul_one, mul_inv_cancel]
  · intro x μ ρ hp
    exact plaqDev_extend_le_of_mem_regularFields (R).D 𝔫.cubeTest.hG hβ hU.mem_regularFields 1 hj
      (hp.trans (subset_inter (hs.trans (R).Y_subset_X) (hΩ.trans inter_subset_right)))
  · intro x hx l hl
    exact hax x (hs hx) l (hl.trans_le (((R).D.toDomSeq.mem_iff x j).1
      ((R).D.mem_toDomSeq_Ω.2 (mem_inter.1 (hΩ hx)).2)))

end CoreLean.WilsonLoop.Label.AreSmallOld

namespace CoreLean.WilsonLoop.StageFrameData

open AverageHolo SmallFieldBlocks LocalisedSetting SupportField SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  [NeZero R] [NeZero R'] {𝔖 𝔗 : LocalisedSetting he R he' R'}
  {n : ℕ} {Y : Finset (Site S.size)} {ν : FlowNumbers}
  {U : GField G S.size} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {Q Qℝ : Set E} {Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {c : E → Config N S.size}
  {T : StageFrameData G S E} {p : E} {m δ : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "child" => bc (DomainSeq.toDomSeq (LocalisedSetting.D' 𝔗))
local notation "parent" => bc (DomainSeq.toDomSeq (LocalisedSetting.D' 𝔖))

/-- Propagate a **specified** real gauge through the parent link.
The previous correction and the outer factor are tested at the parent
centre. The flow is evaluated at the child centre. -/
theorem Ready.stageGauge_near (h : T.Ready 𝔖 hr hG ν U n Y Q Qℝ Cl Cfl cg Cβ c)
    (hn : 𝔗.IsNested 𝔖) (hp : p ∈ Q) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (hd : 2 * (|cg| * stageFlowSize Cl (T.a + T.b)) + T.γ ≤ δ)
    (hm : ∀ x ∈ 𝔗.Y, ∀ y ∈ 𝔖.X, bc 𝔖.D.toDomSeq y = bc 𝔖.D.toDomSeq (parent x) →
      unitNorm ((restrict 𝔖.X U).extend 1).toConfig (T.outer p) (𝔖.D.spacingAt y) y +
        unitNorm ((restrict 𝔖.X U).extend 1).toConfig (T.base p).form (𝔖.D.spacingAt y) y ≤ m)
    (hm' : Cl * m ≤ δ) {g : Site S.size → G.carrier}
    (hk : ∀ x ∈ 𝔗.Y, ∃ w ∈ G.complexified, ‖(w : Mat) - 1‖ ≤ δ ∧
      T.transform p (parent x) = w * g (child x)) :
    ∀ x ∈ 𝔗.Y, ∃ w ∈ G.complexified, ‖(w : Mat) - 1‖ ≤ 11 * δ ∧
      T.gauge 𝔖 p (child x) = w * g (child x) := by
  obtain ⟨_, _, _, hM, hτ, hs, -⟩ := h.link
  obtain ⟨_, hF⟩ := h.state.family
  have hlink := (hM.eval hτ hs ((h.inputs.isChainLinkFamily le_rfl).isLinkArgument p hp)).1
  intro x hx
  have hx' := hn.Y_subset hx
  have hy : child x ∈ 𝔖.Y :=
    𝔗.D'.bc_mem_of_Ω_one_subset ((hn.Ω_subset 1).trans h.collar.Ω_one_subset) hx'
  have hbc : parent (child x) = parent x := by
    rw [𝔗.D'.bc_toDomSeq_eq_centre_cubeOf]
    exact 𝔖.D'.bc_centre_cubeOf (hn.sc_le x)
  obtain ⟨w, hw, hw', he⟩ := hk x hx
  have hg := (g (child x)).prop
  have hυ := hlink.factor_mem x hx'
  have hυ' := (hlink.norm_factor_sub_one_le x hx' m (by
    intro y hy hby
    simpa [argument, stageLinkArgument, unitNorm_zero] using hm x hx y hy hby)).trans hm'
  have hf := hF.gauge_mem p hp _ hy
  have hf' := Units.norm_inv_sub_one_le_two_mul _ ((hF.norm_gauge_sub_one_le p hp _ hy).trans hd)
    (by linarith)
  refine ⟨_, mul_mem (mul_mem hw (GaugeGroup.conj_mem_complexified hg hυ))
    (GaugeGroup.conj_mem_complexified hg (inv_mem hf)), ?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul]
    refine (norm_mul_mul_sub_one_le hw'
      ((LatticePaths.norm_conj_sub_one' (G.unitary _ hg)).trans_le hυ')
      ((LatticePaths.norm_conj_sub_one' (G.unitary _ hg)).trans_le hf')).trans ?_
    have h₂ : δ ^ 2 ≤ δ := by nlinarith
    have h₃ : δ ^ 3 ≤ δ := by nlinarith [mul_le_mul_of_nonneg_right h₂ hδ]
    linarith
  · simp only [gauge, linkGauge, hbc, he, LinkMaps.eval, argument]
    group

local notation "Kax" => Exists.choose (exists_stageRealData_le hr hG)
local notation "cax" => Exists.choose (And.right (Exists.choose_spec
  (exists_stageRealData_le hr hG)))

private theorem cells_threshold (K : ℝ) {c e ϑf ϑ : ℝ}
    (hc : 0 < c) (he : 0 < e) (hf : 0 < ϑf) (hϑ : 0 < ϑ) :
    ∃ δ > (0 : ℝ), δ ≤ 1 / 2 ∧ δ ≤ c ∧ K * (δ + δ) + δ ≤ e ∧
      2 * (K * (δ + δ) + δ) ≤ ϑf ∧
      δ + ((1 + δ) * (1 + δ) * (1 + 11 * δ) - 1) ≤ ϑ := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_mul_le
    [(1, 1 / 2), (1, c), (2 * K + 1, e),
      (2 * (2 * K + 1), ϑf), (48, ϑ)] (by simp [hc, he, hf, hϑ])
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, one_mul] at h
  obtain ⟨hd, ha, hb, ht, hu⟩ := h
  refine ⟨δ, hδ, hd, ha, ?_, ?_, ?_⟩
  · linarith only [hb]
  · linarith only [ht]
  · have h₂ : δ ^ 2 ≤ δ := by nlinarith
    have h₃ : δ ^ 3 ≤ δ := by nlinarith [mul_le_mul_of_nonneg_right h₂ hδ.le]
    linarith only [hu, h₂, h₃]

/-- A joint threshold in (d), chosen before the coupling. Here the factor
`11 δ` comes from the parent, the other two corrections from (c). -/
theorem exists_stageCellsThreshold (hr : G.IsLogRadius r) (hG : G.LieInput)
    {ϑf ϑ : ℝ} (hf : 0 < ϑf) (hϑ : 0 < ϑ) :
    ∃ δ > (0 : ℝ), δ ≤ 1 / 2 ∧ δ ≤ cax ∧
      Kax * (δ + δ) + δ ≤ (exists_hasStageRestriction G).choose ∧
      2 * (Kax * (δ + δ) + δ) ≤ ϑf ∧
      δ + ((1 + δ) * (1 + δ) * (1 + 11 * δ) - 1) ≤ ϑ := by
  have hc := (exists_stageRealData_le hr hG).choose_spec.2.choose_spec.1
  have he := (exists_hasStageRestriction G).choose_spec.1
  exact cells_threshold Kax hc he hf hϑ

end CoreLean.WilsonLoop.StageFrameData
