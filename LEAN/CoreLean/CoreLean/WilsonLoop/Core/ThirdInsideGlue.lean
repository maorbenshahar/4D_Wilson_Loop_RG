module

public import CoreLean.WilsonLoop.Core.GluedFieldRegular
public import CoreLean.WilsonLoop.Core.ThirdCentreContinuation
public import CoreLean.WilsonLoop.Core.ThirdInsideApply
public import CoreLean.WilsonLoop.Core.ThirdPairMoved
public import CoreLean.WilsonLoop.ForMathlib.Logic.Function.PiecewiseFamily

/-!
# The inside fields on the union of the boxes

## Main definitions

`Label.glueThirdInside` takes values at the starting site of each bond, continuing the
forms by zero and the gauges and configuration by one. `ThirdPairData.withInside` keeps
the frame and the base of the pair.

## Main statements

The three sets of `prop:third-inside` are unions over the components contained in the
domain. On these sets each identity and estimate reads only one component. The choice
of component is independent of the complex argument, preserving holomorphy.

## References

Core, `eq:third-inside`, `eq:third-inside-bounds`, `prop:third-pair`(v),(vi).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa LatticePaths

variable {N : ℕ} {G : GaugeGroup N} {S : Scales}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- Insert the fields of `eq:third-inside` into the data of `prop:third-pair`. -/
def ThirdPairData.withInside (D : ThirdPairData N S) (F : ThirdInsideFields G S) :
    ThirdPairData N S :=
  { D with half := F.half.toConfig, innerGauge := F.innerGauge, realGauge := fun x ↦ F.realGauge x
           surfaceForm := F.surfaceForm, surfaceGauge := fun x ↦ F.surfaceGauge x }

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {Y : Finset (C.pi n ℓ.ord_le).Idx}

/-- The cutoffs and the frame of `prop:third-pair` are unchanged. -/
theorem IsThirdPairData.withInside {D : ThirdPairData N C.toScales} {eMc : ℕ}
    {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N C.size}
    (h : ℓ.IsThirdPairData P 𝒳 Y eMc v A D) (F : ThirdInsideFields G C.toScales) :
    ℓ.IsThirdPairData P 𝒳 Y eMc v A (D.withInside F) :=
  { h with }

variable {F : {X // X ∈ 𝒳 ∧ X ⊆ Y} → ThirdInsideFields G C.toScales}
  {X : {X // X ∈ 𝒳 ∧ X ⊆ Y}} {x : Site C.size}

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
include h𝒳 hY

/-- `Y_h` is the union over precisely the components in `Y` (Core, `prop:third-inside`). -/
theorem mem_thirdBoxRegion_iff :
    x ∈ ℓ.thirdBoxRegion P 𝒳 Y ↔ ∃ X : {X // X ∈ 𝒳 ∧ X ⊆ Y}, x ∈ ℓ.oldNbhd X (P.oldOrder n) 3 := by
  have sub (Z) (hZ : Z ∈ 𝒳) :=
    (h𝒳 Z hZ).oldNbhd_subset_unionSites le_rfl (h𝒳 Z hZ).oldOrder_lt (k := 3) (by norm_num)
  constructor
  · intro hx
    obtain ⟨hxY, hx₃⟩ := mem_inter.1 hx
    obtain ⟨Z, hZ, hz⟩ := mem_chainNbhd.1 hx₃
    exact ⟨⟨Z, hZ, hY.subset_of_mem_unionSites hZ (sub Z hZ hz) hxY⟩, hz⟩
  · rintro ⟨Z, hz⟩
    exact mem_inter.2 ⟨unionSites_mono Z.2.2 (sub _ Z.2.1 hz), mem_chainNbhd.2 ⟨_, Z.2.1, hz⟩⟩

/-- The inner set of the union is the union of the inner sets in `prop:third-inside`:
within distance `σ` of a box a point of the union belongs to that box.
The Core names all of `Y_h^-`. By the convention after `def:successive-sequences` we read
the interior bounds on `Y_h^- ∩ W⁺` (MathePhysics#87). -/
theorem mem_thirdBoxInner_iff :
    x ∈ ℓ.thirdBoxInner P 𝒳 Y ↔
      ∃ X : {X // X ∈ 𝒳 ∧ X ⊆ Y}, x ∈ ℓ.boxHalfInner P.toOperationParams X := by
  constructor
  · intro hx
    obtain ⟨hx₃, hd⟩ := mem_filter.1 hx
    obtain ⟨Z, hz⟩ := (h𝒳.mem_thirdBoxRegion_iff hY).1 (mem_inter.1 hx₃).1
    refine ⟨Z, mem_boxHalfInner.2 ⟨mem_inter.2 ⟨hz, (mem_inter.1 hx₃).2⟩, fun z h ↦ ?_⟩⟩
    by_contra! hlt
    have hz' : z ∈ ℓ.thirdBoxRegion P 𝒳 Y := by_contra fun hn ↦ hlt.not_ge (hd z hn)
    exact h (h𝒳.mem_oldNbhd_of_dinf_le Z.2.1 (by norm_num) (by norm_num) hz
      (mem_inter.1 hz').2 (by omega))
  · rintro ⟨Z, hz⟩
    obtain ⟨hx₃, hd⟩ := mem_boxHalfInner.1 hz
    exact mem_filter.2 ⟨mem_inter.2 ⟨(h𝒳.mem_thirdBoxRegion_iff hY).2
      ⟨Z, (mem_inter.1 hx₃).1⟩, (mem_inter.1 hx₃).2⟩, fun z hn ↦
      hd z fun h ↦ hn ((h𝒳.mem_thirdBoxRegion_iff hY).2 ⟨Z, h⟩)⟩

/-- The surface strip `K₂` is the union of the strips in `prop:third-inside`. A point of
another component cannot supply the near point of the complement. -/
theorem mem_thirdSurface_iff :
    x ∈ ℓ.thirdSurface P 𝒳 Y ↔ ∃ X : {X // X ∈ 𝒳 ∧ X ⊆ Y},
      x ∈ ℓ.chainStrip P.toOperationParams {X.val} (chainWidth C n P.toOperationParams / 4) := by
  simp only [thirdSurface, mem_inter, mem_chainStrip, chainNbhd_singleton]
  constructor
  · rintro ⟨hxY, ⟨p, hp, hxp⟩, z, hz, hxz⟩
    obtain ⟨Z, hZ, hpZ⟩ := mem_chainNbhd.1 hp
    have hxZ : x ∈ ℓ.oldNbhd Z (P.oldOrder n) 3 := by
      by_contra h
      have := (h𝒳 Z hZ).chainWidth_lt_dinf hpZ h
      rw [dinf_comm] at this
      omega
    have hsub := (h𝒳 Z hZ).oldNbhd_subset_unionSites le_rfl (h𝒳 Z hZ).oldOrder_lt
      (k := 3) (by norm_num)
    exact ⟨⟨Z, hZ, hY.subset_of_mem_unionSites hZ (hsub hxZ) hxY⟩,
      ⟨p, hpZ, hxp⟩, z, fun h ↦ hz (mem_chainNbhd.2 ⟨Z, hZ, h⟩), hxz⟩
  · rintro ⟨Z, ⟨p, hp, hxp⟩, z, hz, hxz⟩
    have hxZ : x ∈ ℓ.oldNbhd Z (P.oldOrder n) 3 := by
      by_contra h
      have := (h𝒳 _ Z.2.1).chainWidth_lt_dinf hp h
      rw [dinf_comm] at this
      omega
    exact ⟨(mem_inter.1 ((h𝒳.mem_thirdBoxRegion_iff hY).2 ⟨Z, hxZ⟩)).1,
      ⟨p, mem_chainNbhd.2 ⟨_, Z.2.1, hp⟩, hxp⟩, z, fun h ↦ hz
        (h𝒳.mem_oldNbhd_of_dinf_le Z.2.1 (by norm_num) (by norm_num) hxZ h (by omega)), hxz⟩

end AreSmallOld

variable (ℓ P 𝒳 Y F) in
/-- The fields selected at a site of the union of the boxes of `prop:third-inside`. -/
def thirdInsideAt (x : Site C.size) : ThirdInsideFields G C.toScales :=
  Function.piecewiseFamily (fun X z ↦ z ∈ ℓ.oldNbhd X.val (P.oldOrder n) 3) (fun X _ ↦ F X)
    (fun _ ↦ { half := 1, innerForm := 0, realForm := 0, surfaceForm := 0
               innerGauge := 1, realGauge := 1, surfaceGauge := 1 }) x

variable (ℓ P 𝒳 Y F) in
/-- Glue the fields of `eq:third-inside`, using the starting site on positive bonds. -/
def glueThirdInside : ThirdInsideFields G C.toScales where
  half μ z := (ℓ.thirdInsideAt P 𝒳 Y F z).half μ z
  innerForm μ z := (ℓ.thirdInsideAt P 𝒳 Y F z).innerForm μ z
  realForm μ z := (ℓ.thirdInsideAt P 𝒳 Y F z).realForm μ z
  surfaceForm μ z := (ℓ.thirdInsideAt P 𝒳 Y F z).surfaceForm μ z
  innerGauge z := (ℓ.thirdInsideAt P 𝒳 Y F z).innerGauge z
  realGauge z := (ℓ.thirdInsideAt P 𝒳 Y F z).realGauge z
  surfaceGauge z := (ℓ.thirdInsideAt P 𝒳 Y F z).surfaceGauge z

namespace AreSmallOld

variable (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hY : Cubes.IsUnionOfComponents 𝒳 Y)
include h𝒳

/-- The choice on a component in `prop:third-inside` is unique. -/
theorem thirdInsideAt_eq (F : {X // X ∈ 𝒳 ∧ X ⊆ Y} → ThirdInsideFields G C.toScales)
    (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3) : ℓ.thirdInsideAt P 𝒳 Y F x = F X := by
  refine Function.piecewiseFamily_of_unique (i := X) hx fun Z hz ↦ Subtype.ext ?_
  exact eq_of_mem_unionSites_of_mem_largeComponents (h𝒳 _ Z.2.1).mem_largeComponents
    (h𝒳 _ X.2.1).mem_largeComponents
    ((h𝒳 _ Z.2.1).oldNbhd_subset_unionSites le_rfl (h𝒳 _ Z.2.1).oldOrder_lt (by norm_num) hz)
    ((h𝒳 _ X.2.1).oldNbhd_subset_unionSites le_rfl (h𝒳 _ X.2.1).oldOrder_lt (by norm_num) hx)

/-- The half field agrees on the bonds of each box in `prop:third-inside`. -/
theorem glueThirdInside_half (F : {X // X ∈ 𝒳 ∧ X ⊆ Y} → ThirdInsideFields G C.toScales)
    (X : {X // X ∈ 𝒳 ∧ X ⊆ Y}) :
    EqOnBondsIn (ℓ.oldNbhd X (P.oldOrder n) 3) (F X).half.toConfig
      (ℓ.glueThirdInside P 𝒳 Y F).half.toConfig := by
  apply eqOnBondsIn_toConfig_iff.2
  intro b hb
  simp only [glueThirdInside, h𝒳.thirdInsideAt_eq F (X := X) (mem_bondsIn.1 hb).1]

include hY

/-- The two ends of a bond of the union in `eq:third-inside` belong to one box. -/
theorem exists_mem_bondsIn_oldNbhd {b : Fin 4 × Site C.size}
    (hb : b ∈ bondsIn (ℓ.thirdBoxRegion P 𝒳 Y)) :
    ∃ X : {X // X ∈ 𝒳 ∧ X ⊆ Y}, b ∈ bondsIn (ℓ.oldNbhd X (P.oldOrder n) 3) := by
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
  obtain ⟨Z, hz⟩ := (h𝒳.mem_thirdBoxRegion_iff hY).1 h₁
  exact ⟨Z, mem_bondsIn.2 ⟨hz, h𝒳.mem_oldNbhd_of_dinf_le Z.2.1 (by norm_num) (by norm_num) hz
    (mem_inter.1 h₂).2 ((dinf_self_add_unit _ _).trans
      (C.L_pos.trans_le (L_le_chainWidth _ _ _)))⟩⟩

/-- Holomorphy of the first form and transformation survives gluing
(Core, `prop:third-inside`, `prop:third-pair`). -/
theorem analyticOnNhd_glueThirdInside {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : Set E} {f : E → {X // X ∈ 𝒳 ∧ X ⊆ Y} → ThirdInsideFields G C.toScales}
    (hf : ∀ X, AnalyticOnNhd ℂ (fun b ↦ (f b X).innerForm) s)
    (hw : ∀ X z, AnalyticOnNhd ℂ (fun b ↦ ((f b X).innerGauge z : Mat)) s) :
    AnalyticOnNhd ℂ (fun b ↦ (ℓ.glueThirdInside P 𝒳 Y (f b)).innerForm) s ∧
      ∀ z, AnalyticOnNhd ℂ (fun b ↦ ((ℓ.glueThirdInside P 𝒳 Y (f b)).innerGauge z : Mat)) s := by
  have key (z : Site C.size) : (∀ μ, AnalyticOnNhd ℂ
      (fun b ↦ (ℓ.thirdInsideAt P 𝒳 Y (f b) z).innerForm μ z) s) ∧
      AnalyticOnNhd ℂ (fun b ↦ ((ℓ.thirdInsideAt P 𝒳 Y (f b) z).innerGauge z : Mat)) s := by
    by_cases hz : z ∈ ℓ.thirdBoxRegion P 𝒳 Y
    · obtain ⟨Z, h⟩ := (h𝒳.mem_thirdBoxRegion_iff hY).1 hz
      simp only [h𝒳.thirdInsideAt_eq _ (X := Z) h]
      exact ⟨fun μ b hb ↦ analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hf Z b hb) μ) z, hw Z z⟩
    · have hn := not_exists.1 (mt (h𝒳.mem_thirdBoxRegion_iff hY).2 hz)
      simp only [thirdInsideAt, Function.piecewiseFamily_of_forall_not hn]
      exact ⟨fun _ ↦ analyticOnNhd_const, analyticOnNhd_const⟩
  exact ⟨fun b hb ↦ analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun z ↦
    (key z).1 μ b hb, fun z ↦ (key z).2⟩

variable {β e : ℝ} {d : ℕ} {cr c : Config N C.size}
  (hF : ∀ X, ℓ.IsThirdInside P X.val cr c (F X) β e d)
  (hL : 28 ≤ C.L)

include hF hL

/-- Both moves on `Y_h^-` retain the full sum and the modulus in `eq:third-inside-bounds`.
In particular the second move can be used with a term background.

The Core names all of `Y_h^-`. By the convention after `def:successive-sequences` we read
the interior bounds on `Y_h^- ∩ W⁺` (MathePhysics#87). -/
theorem glueThirdInside_bounds (hx : x ∈ ℓ.thirdBoxInner P 𝒳 Y) :
    InsideBoundAt C.toScales cr (ℓ.glueThirdInside P 𝒳 Y F).innerForm
      (ℓ.glueThirdInside P 𝒳 Y F).innerGauge (ℓ.toDomainSeq.toDomSeq.sc x) x β
      (oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e) ∧
    InsideBoundAt C.toScales (ℓ.glueThirdInside P 𝒳 Y F).half.toConfig
      (ℓ.glueThirdInside P 𝒳 Y F).realForm (fun z ↦ (ℓ.glueThirdInside P 𝒳 Y F).realGauge z)
      (ℓ.toDomainSeq.toDomSeq.sc x) x β
      (oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc x) * e) := by
  obtain ⟨Z, hz⟩ := (h𝒳.mem_thirdBoxInner_iff hY).1 hx
  have hj := h𝒳.sc_label_le_oldOrder (thirdBoxInner_subset_thirdBox hx)
  have hpow := Nat.pow_le_pow_right C.L_pos (hj.trans (Nat.le_add_left _ C.eM))
  have hpos := pow_pos C.L_pos (C.eM + P.oldOrder n)
  have hsub (y) (hy : dinf x y ≤ C.L ^ ℓ.toDomainSeq.toDomSeq.sc x + 2) :=
    mem_oldNbhd_three_of_dinf_le hL hz (z := y) (by rw [dinf_comm]; omega)
  have h := h𝒳.thirdInsideAt_eq F (X := Z) (mem_inter.1 (mem_boxHalfInner.1 hz).1).1
  refine ⟨((hF Z).inner_le x hz).congr hsub (.refl _ _) ?_ ?_,
    ((hF Z).real_le x hz).congr hsub (h𝒳.glueThirdInside_half F Z) ?_ ?_⟩
  all_goals first
    | exact fun b hb ↦ by
        simp only [glueThirdInside, h𝒳.thirdInsideAt_eq F (X := Z) (mem_bondsIn.1 hb).1]
    | simp only [glueThirdInside, h]

omit hY in
/-- Bounds of the third move in `eq:third-inside-bounds` on any strip for which the
component estimate holds, within half the width `σ` of the surface. -/
theorem glueThirdInside_surface (hd : 2 * d ≤ chainWidth C n P.toOperationParams)
    (hx : x ∈ ℓ.chainStrip P.toOperationParams {X.val} d) :
    InsideBoundAt C.toScales 1 (ℓ.glueThirdInside P 𝒳 Y F).surfaceForm
      (fun z ↦ (ℓ.glueThirdInside P 𝒳 Y F).surfaceGauge z) (P.oldOrder n) x β e := by
  have hw : 28 * C.L ^ P.oldOrder n ≤ chainWidth C n P.toOperationParams := by
    rw [chainWidth, pow_succ, mul_comm (C.L ^ P.oldOrder n)]
    exact (Nat.mul_le_mul_right _ hL).trans (Nat.le_mul_of_pos_left _
      (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)))
  have hpos := pow_pos C.L_pos (P.oldOrder n)
  have hsub (z) (hz : dinf x z ≤ C.L ^ P.oldOrder n + 2) :
      z ∈ ℓ.oldNbhd X (P.oldOrder n) 3 := by
    by_contra h
    have := (h𝒳 _ X.2.1).chainWidth_lt_dinf_add hx (Or.inr h)
    rw [dinf_comm] at this
    omega
  refine ((hF X).surface_le x hx).congr hsub (.refl _ _) (fun b hb ↦ ?_) ?_
  · simp only [glueThirdInside, h𝒳.thirdInsideAt_eq F (X := X) (mem_bondsIn.1 hb).1]
  · simp only [glueThirdInside, h𝒳.thirdInsideAt_eq F (X := X) (hsub x (by simp))]

omit hL in
/-- Values of the forms and the complex gauge everywhere, including the continuation by
zero and one outside the boxes of `prop:third-inside`. -/
theorem glueThirdInside_mem (μ : Fin 4) (z : Site C.size) :
    (ℓ.glueThirdInside P 𝒳 Y F).innerForm μ z ∈ G.lieC ∧
    (ℓ.glueThirdInside P 𝒳 Y F).realForm μ z ∈ G.lie ∧
    (ℓ.glueThirdInside P 𝒳 Y F).surfaceForm μ z ∈ G.lie ∧
    (ℓ.glueThirdInside P 𝒳 Y F).innerGauge z ∈ G.complexified := by
  by_cases hz : z ∈ ℓ.thirdBoxRegion P 𝒳 Y
  · obtain ⟨Z, h⟩ := (h𝒳.mem_thirdBoxRegion_iff hY).1 hz
    simp only [glueThirdInside, h𝒳.thirdInsideAt_eq F (X := Z) h]
    exact ⟨(hF Z).inner.mem_lieC _ _, (hF Z).real_mem _ _, (hF Z).surface_mem _ _,
      (hF Z).inner.gauge_mem_complexified _⟩
  · have hn := not_exists.1 (mt (h𝒳.mem_thirdBoxRegion_iff hY).2 hz)
    simp only [glueThirdInside, thirdInsideAt, Function.piecewiseFamily_of_forall_not hn]
    exact ⟨GaugeGroup.lie_subset_lieC G.zero_mem_lie, G.zero_mem_lie, G.zero_mem_lie, one_mem _⟩

omit hL in
/-- The second identity of `eq:third-inside` on all boxes. -/
theorem glueThirdInside_real_eq :
    EqOnBondsIn (ℓ.thirdBox P 𝒳 Y) cr
      ((expMul (C.spacing 0 : ℂ) (ℓ.glueThirdInside P 𝒳 Y F).realForm
        (ℓ.glueThirdInside P 𝒳 Y F).half.toConfig).gauge
          fun z ↦ (ℓ.glueThirdInside P 𝒳 Y F).realGauge z) := by
  intro b hb
  obtain ⟨Z, hz⟩ := h𝒳.exists_mem_bondsIn_oldNbhd hY (bondsIn_mono inter_subset_left hb)
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hz
  have hp := mem_bondsIn.1 (bondsIn_mono inter_subset_right hb)
  rw [(hF Z).real_eq b (mem_bondsIn.2 ⟨mem_inter.2 ⟨h₁, hp.1⟩, mem_inter.2 ⟨h₂, hp.2⟩⟩)]
  simp only [Config.gauge, expMul, glueThirdInside, GField.toConfig,
    h𝒳.thirdInsideAt_eq F (X := Z) h₁, h𝒳.thirdInsideAt_eq F (X := Z) h₂]

omit hF in
/-- **The inside input to `prop:third-pair`**. On every component use the fields of
`prop:third-inside` for the same two configurations. The data of the base and the frame in
`D` stay fixed. The strip may extend beyond `K₂`, up to half the width of the collar.

The Core names all of `Y_h^-`. By the convention after `def:successive-sequences` we read
the interior bounds on `Y_h^- ∩ W⁺` (MathePhysics#87). -/
theorem isThirdPairInside_glue [NeZero N] [CompactSpace G.carrier]
    (D : ThirdPairData N C.toScales)
    {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
    {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
    {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
    {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
    {c₉ B₈ ε εs : ℝ} {U : GField G C.size} {Z : ℓ.ChainCentre G}
    (hZ : h𝒳.IsThirdCentreAt hL 𝔫 R ((C.pi n ℓ.ord_le).unionSites Y) 𝒵 f K Kd c₉ B₈ ε εs U Z)
    (hF : ∀ X, ℓ.IsThirdInside P X.val Z.field₁.toConfig D.third (F X) β e d)
    (hhalf : ∀ X, (F X).half = (ℓ.boxHalfMinimiser P X 𝔫 (f X).old).extend (f X).old.background)
    (hd : chainWidth C n P.toOperationParams / 4 ≤ d)
    (hd' : 2 * d ≤ chainWidth C n P.toOperationParams) :
    ℓ.IsThirdPairInside P 𝒳 Y G β e Z.field₁.toConfig
      (ℓ.glueThirdInside P 𝒳 Y F).innerForm
      (ℓ.glueThirdInside P 𝒳 Y F).realForm (D.withInside (ℓ.glueThirdInside P 𝒳 Y F)) := by
  have hmem := h𝒳.glueThirdInside_mem hY hF
  have hb := fun x hx ↦ h𝒳.glueThirdInside_bounds hY (x := x) hF hL hx
  have hs (z) (hz : z ∈ ℓ.thirdSurface P 𝒳 Y) :
      InsideBoundAt C.toScales 1 (ℓ.glueThirdInside P 𝒳 Y F).surfaceForm
        (fun u ↦ (ℓ.glueThirdInside P 𝒳 Y F).surfaceGauge u) (P.oldOrder n) z β e := by
    obtain ⟨Z, h⟩ := (h𝒳.mem_thirdSurface_iff hY).1 hz
    exact h𝒳.glueThirdInside_surface (X := Z) hF hL hd'
      (inter_subset_inter (siteNbhd_mono Subset.rfl hd) (siteNbhd_mono Subset.rfl hd) h)
  refine {
    third_eq := ?_
    real_eq := h𝒳.glueThirdInside_real_eq hY hF
    half_eq := ?_
    off_support := ?_
    forms_zero := ?_
    gauges_one := ?_
    inner_mem := fun b _ ↦ (hmem b.1 b.2).1
    real_mem := fun μ z ↦ (hmem μ z).2.1
    surface_mem := fun μ z ↦ (hmem μ z).2.2.1
    innerGauge_mem := fun z _ ↦ (hmem 0 z).2.2.2
    realGauge_mem := fun z ↦ ((ℓ.glueThirdInside P 𝒳 Y F).realGauge z).property
    surfaceGauge_mem := fun z ↦ ((ℓ.glueThirdInside P 𝒳 Y F).surfaceGauge z).property
    inner_le := fun z hz ↦ (hb z hz).1.unit
    inner_second_le := fun z hz ↦ (hb z hz).1.second_le
    real_le := fun z hz ↦ (hb z hz).2.unit
    real_second_le := fun z hz ↦ (hb z hz).2.second_le
    surface_le := fun z hz ↦ (hs z hz).unit
    surface_second_le := fun z hz ↦ (hs z hz).second_le
    innerGauge_le := fun z hz ↦ (hb z hz).1.gauge_le
    realGauge_le := fun z hz ↦ (hb z hz).2.gauge_le
    surfaceGauge_le := fun z hz ↦ (hs z hz).gauge_le }
  · intro b h
    obtain ⟨Z, hz⟩ := h𝒳.exists_mem_bondsIn_oldNbhd hY (bondsIn_mono inter_subset_left h)
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hz
    have hp := mem_bondsIn.1 (bondsIn_mono inter_subset_right h)
    have hbs : b ∈ bondsIn (ℓ.boxHalfSites P Z) :=
      mem_bondsIn.2 ⟨mem_inter.2 ⟨h₁, hp.1⟩, mem_inter.2 ⟨h₂, hp.2⟩⟩
    simp only [ThirdPairData.withInside, (hF Z).inner.eq_gauge_moveC b hbs,
      RetainedSmallField.SignedPerm.expMul_eq_moveC, Config.gauge, AverageHolo.moveC,
      Pi.smul_apply, glueThirdInside, h𝒳.thirdInsideAt_eq F (X := Z) h₁,
      h𝒳.thirdInsideAt_eq F (X := Z) h₂]
  · intro b h
    obtain ⟨Z, hz⟩ := h𝒳.exists_mem_bondsIn_oldNbhd hY
      (bondsIn_mono (sdiff_subset.trans inter_subset_left) h)
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hz
    have hsub : ℓ.oldNbhd Z (P.oldOrder n) 1 ⊆ ℓ.chainNbhd P.toOperationParams 𝒳 1 :=
      fun z hu ↦ mem_chainNbhd.2 ⟨_, Z.2.1, hu⟩
    have heq := (hF Z).surface_eq b (mem_bondsIn.2
      ⟨mem_sdiff.2 ⟨h₁, fun hu ↦ (mem_sdiff.1 (mem_bondsIn.1 h).1).2 (hsub hu)⟩,
       mem_sdiff.2 ⟨h₂, fun hu ↦ (mem_sdiff.1 (mem_bondsIn.1 h).2).2 (hsub hu)⟩⟩)
    refine ((h𝒳.glueThirdInside_half F Z b hz).symm.trans heq).trans ?_
    simp only [ThirdPairData.withInside, Config.gauge, expMul, glueThirdInside,
      h𝒳.thirdInsideAt_eq F (X := Z) h₁, h𝒳.thirdInsideAt_eq F (X := Z) h₂]
  · intro b hb hp
    obtain ⟨X, hx⟩ := h𝒳.exists_mem_bondsIn_oldNbhd hY hb
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hx
    obtain ⟨h₁', h₂'⟩ := notMem_Ω_one_of_notMem_bondsIn_supportPlus hp
    refine ⟨(hF X).layer_zero b (mem_bondsIn.2
      ⟨mem_sdiff.2 ⟨h₁, h₁'⟩, mem_sdiff.2 ⟨h₂, h₂'⟩⟩), ?_⟩
    refine Eq.trans ?_ (h𝒳.glueThirdInside_half F X b hx)
    rw [hhalf X]
    have hmem : X.val ∈ ℓ.componentsIn 𝒳 ((C.pi n ℓ.ord_le).unionSites Y) :=
      mem_componentsIn.2 ⟨X.2.1, unionSites_mono X.2.2⟩
    have hbx := bondsIn_mono (h𝒳 _ X.2.1).oldNbhd_oldOrder_three_subset_unionSites hx
    exact congrArg Subtype.val ((hZ.field₁_eq_old hmem hbx hp).trans
      (SupportField.extend_of_notMem _ _ (fun h ↦ hp (bondsIn_mono inter_subset_right h))).symm)
  · intro b hb
    obtain ⟨X, hx⟩ := h𝒳.exists_mem_bondsIn_oldNbhd hY (bondsIn_mono sdiff_subset hb)
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hx
    have h₀ : b ∈ bondsIn (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.Ω 1) :=
      mem_bondsIn.2 ⟨mem_sdiff.2 ⟨h₁, (mem_sdiff.1 (mem_bondsIn.1 hb).1).2⟩,
        mem_sdiff.2 ⟨h₂, (mem_sdiff.1 (mem_bondsIn.1 hb).2).2⟩⟩
    simp only [glueThirdInside, h𝒳.thirdInsideAt_eq F (X := X) h₁]
    exact ⟨(hF X).inner_zero b h₀, (hF X).real_zero b h₀⟩
  · intro x hx
    obtain ⟨X, h⟩ := (h𝒳.mem_thirdBoxRegion_iff hY).1 (mem_sdiff.1 hx).1
    simp only [ThirdPairData.withInside, glueThirdInside, h𝒳.thirdInsideAt_eq F (X := X) h]
    obtain ⟨h₁, h₂⟩ := (hF X).gauges_one x (mem_sdiff.1 hx).2
    exact ⟨h₁, congrArg Subtype.val h₂⟩

end AreSmallOld
end Label

end CoreLean.WilsonLoop

end
