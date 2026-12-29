module

public import CoreLean.WilsonLoop.Core.FrameBaseAtLinkSettings
public import CoreLean.WilsonLoop.Core.ThroughAssemblyProduct

/-!
# The first passage through a formation

## Main statements

* `first_finer` compares the new localisation to the preceding third setting.
* `exists_frameNumbers` chooses the constants of `lem:frame-base` before
  the two settings or the parameter space have been specified.
* `FrameInput.frame` applies the link lemma in the three later settings.

## References

Core `lem:frame-base`, `prop:membership-through`, `eq:nested-units`,
`eq:through-field`, `def:chain-base`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa SmallFieldBlocks Transports

variable {N R : ℕ} {G : GaugeGroup N} {C : CubeSystem} {𝔟 : BoundaryParams C G}
  {T : ThroughFormation} {D : T.Geometry 𝔟 R} {i s r : Fin (R + 1)} {ν : FlowNumbers}
  {x : Site C.size} {a b : ℝ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open SupportField RetainedVariational SequenceIndex

namespace ThroughFormation.Geometry

local notation "Source" =>
  Label.AreSmallOld.thirdSetting (Level.smallOld (D.level s)) 𝔟 D.large (Level.Y₁ (D.level s))

/-- The first setting is finer than the third setting of the upper operation
of the first kind. At positive orders the localised domains lie in `Y₃`, so
the cut in the sequence of the upper label has no effect. -/
theorem first_finer (hs : s < r) (ht : ¬ T.second s) (ho : T.n r ≤ T.n s) :
    ((D.level r).smallOld.firstSetting 𝔟 D.large (D.level r).Y₃).IsFiner (Source) := by
  have h := ((D.level r).smallOld.isFiner_labelSetting (ℓ := (D.level s).term)
    (hL := D.large) ho (D.level r).collars (subset_inter (D.Y_subset_Y₁ hs) Subset.rfl)
    (fun _ hx ↦ D.m_le_o hs ((D.level r).Y₃_subset hx))).1
  refine ⟨(D.level r).collars.third.trans (subset_thirdSetting_of_first hs ht), ?_, h.unit_le⟩
  intro j x hx
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [DomainSeq.Ω_zero]
    exact mem_univ _
  have h₃ : x ∈ (D.level r).Y₃ :=
    DomainSeq.localisedSeq_Ω_one_subset (heMc_le := 𝔟.eMc_le_eM) (hR := le_rfl)
      (((D.level r).smallOld.firstSetting 𝔟 D.large (D.level r).Y₃).D'.Ω_anti hj hx)
  rw [Label.AreSmallOld.mem_thirdSetting_iff_of_far
    (notMem_cut hs ((D.level r).Y₃_subset h₃) (fun h ↦ ht h.1))]
  exact h.Ω_subset j hx

variable [NeZero N] [CompactSpace G.carrier]

/-- Uniform numbers of Core `lem:frame-base` specialised to a chain link.
The source enters with the coefficient from `eq:link-bounds`. -/
structure FrameNumbers (𝔟 : BoundaryParams C G) (ν : FlowNumbers)
    (B₃ c Cfl Cl cg ϑ : ℝ) where
  δ : ℝ
  threshold : ℝ
  K : ℝ
  positive : 0 < δ
  upper : 0 < threshold
  one : 1 ≤ K
  link : ∀ {S₂ S : LocalisedSetting C.eM_le_mT 27 𝔟.heMc 27}
    {U : GField G C.size} {t₂ : ℝ} {Z₂ : MinimiserCentre G C.toScales}
    {M : LinkMaps N C.toScales G} {n Y ϑcol ϑf Cβ},
    LocalisedSetting.IsFrameSetting S₂ S 𝔟.hr 𝔟.hG ν B₃ c U M.refConst t₂ M.centre Z₂ →
    t₂ ≤ threshold →
    S.AreLinkMaps n Y 𝔟.hr 𝔟.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ (restrict S.X U) M →
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {A Aℝ : Set E}
      {J : E → LinkArgument N C.toScales} {τ u : ℝ},
    S.IsChainLinkFamily n Y 𝔟.hG ν (restrict S.X U) M.centre τ τ u A Aℝ J →
    0 ≤ τ → M.refConst + τ ≤ δ → 0 ≤ u → u ≤ δ →
    S₂.HasFrameBaseAtLink S 𝔟.hr 𝔟.hG ν threshold K U t₂ Z₂
      (K * (M.refConst + τ + (2 + 2 * Cl) * u)) A Aℝ
      (fun p ↦ ⟨(J p).toFlowBase, M.move (J p), M.exponent (J p)⟩) M.field M.gauge

/-- Choose the numbers for all the links of the formation, Core `lem:frame-base`. -/
theorem exists_frameNumbers (𝔟 : BoundaryParams C G) (hG : G.carrier ≤ G.complexified) :
    ∃ c > (0 : ℝ), ∀ {ν : FlowNumbers} {B₃ Cfl Cl ϑ : ℝ} (cg : ℝ),
      ν.IsFrameNumbers B₃ c → 0 ≤ ν.rate → 0 ≤ Cfl → 0 ≤ Cl → 0 < ϑ →
      Nonempty (FrameNumbers 𝔟 ν B₃ c Cfl Cl cg ϑ) := by
  obtain ⟨c, hc, H⟩ := LocalisedSetting.exists_isFrameBase_of_isChainLinkFamily
    𝔟.hr 𝔟.hG hG C.L
  refine ⟨c, hc, fun {_ _ _ _ _} cg hν hd hfl hl hϑ ↦ ?_⟩
  obtain ⟨δ, t, K, hδ, ht, hk, h⟩ := H cg hν hd hfl hl hϑ
  refine ⟨⟨δ, t, K, hδ, ht, hk, ?_⟩⟩
  intro S₂ S U t₂ Z₂ M n Y ϑcol ϑf Cβ hs ht₂ hm E _ _ A Aℝ J τ u hJ hτ he hu hu'
  exact h rfl hs ht₂ hm.isCollarFlowMap hm.isChainLinkMap hJ hτ he hu hu'

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {A Aℝ : Set E} {O : ∀ j, D.Operation E j} {p : E} {g : ∀ j, (D.level j).Grids}
  {H : Constants 𝔟 ν} {α σ τ' : ℝ} {J : E → Form1 N C.size}

/-- The link family and reference centres used in the first passage. The
upper data are those of `lem:chain-link`, the lower centres those of
`lem:local-reference`. The field and the gauges are derived below. -/
structure FrameInput (H : Constants 𝔟 ν) (r : Fin (R + 1))
    (A Aℝ : Set E) (U : GField G C.size) (F J : E → Form1 N C.size) (α σ τ' : ℝ) where
  c : ℝ
  Cfl : ℝ
  Cl : ℝ
  cg : ℝ
  ϑ : ℝ
  ϑcol : ℝ
  ϑf : ℝ
  Cβ : ℝ → ℝ
  τ : ℝ
  u : ℝ
  M : LinkMaps N C.toScales G
  I : E → LinkArgument N C.toScales
  numbers : FrameNumbers 𝔟 ν H.J.B₃ c Cfl Cl cg ϑ
  maps : (Source).AreLinkMaps (T.n s) (D.level s).Y₁ 𝔟.hr 𝔟.hG ν ϑcol ϑf ϑ Cl Cfl cg Cβ
    (restrict (Source).X U) M
  family : (Source).IsChainLinkFamily (T.n s) (D.level s).Y₁ 𝔟.hG ν (restrict (Source).X U)
    M.centre τ τ u A Aℝ I
  config : ∀ p ∈ A, EqOnBondsIn (Source).Y (I p).config
    (expMul (C.spacing 0 : ℂ) (F p) U.toConfig)
  field : ∀ p ∈ A, J p = M.field ⟨(I p).toFlowBase, M.move (I p), M.exponent (I p)⟩
  support : ∃ h, (Source).IsSupport H.J.eM₁ h H.J.R₂
  reference : IsReferenceField (Source) 𝔟.hG M.refConst (restrict (Source).X U)
  centre : (Source).IsReferenceCentre 𝔟.hr 𝔟.hG ν (restrict (Source).X U) M.centre
  radius : M.centre.radius ≤ c
  bound : ν.bound * M.centre.radius ≤ c
  centres : ∀ S, (D.level r).IsSetting D.large S →
    ∃ Z, S.IsReferenceCentre 𝔟.hr 𝔟.hG ν (restrict S.X U) Z ∧ ν.bound * Z.radius ≤ c
  rate : 0 ≤ ν.rate
  link : 0 ≤ Cl
  ref : 0 ≤ M.refConst
  nonneg : 0 ≤ τ
  size : 0 ≤ u
  base_le : M.refConst + τ ≤ numbers.δ
  source_le : u ≤ numbers.δ
  base_small : τ ≤ ϑ
  source_small : u ≤ ϑ
  regular : H.CR * α ≤ numbers.threshold
  small : σ ≤ numbers.threshold
  half : numbers.K * (M.refConst + τ + (2 + 2 * Cl) * u) ≤ 1 / 2
  coeff : numbers.K * (H.CR * α + σ) ≤ τ'

variable {U : GField G C.size} {F : E → Form1 N C.size}
  {KΛ t τ : ℝ}

private theorem FrameInput.atSetting (W : FrameInput (D := D) (s := s) H r A Aℝ U F J α σ τ')
    (hs : s < r) (ht : ¬ T.second s) (ho : T.n r ≤ T.n s) (hd : D.Domains r (g r))
    (base : D.BaseAt s (g s) ν A Aℝ U F KΛ t τ)
    (hU : IsUnitRegularOn C.toScales 𝔟.hG (D.level r).Y (D.units r) α U.toConfig)
    (hα : 0 ≤ α) (hc : α ≤ H.cR)
    (hM : α ≤ H.J.B₃ * (H.J.a₁v * H.J.R₂ * H.J.M₁ / (54 * C.M)))
    (S) (hS : (D.level r).IsSetting D.large S) :
    ∃ Z, S.IsReferenceCentre 𝔟.hr 𝔟.hG ν (restrict S.X U) Z ∧ S.D'.ContainsLayerBlocks S.Y ∧
      S.HasFrameBaseAtLink (Source) 𝔟.hr 𝔟.hG ν W.numbers.threshold W.numbers.K U
        (H.CR * α) Z (W.numbers.K * (W.M.refConst + W.τ + (2 + 2 * W.Cl) * W.u)) A Aℝ
        (fun p ↦ ⟨(W.I p).toFlowBase, W.M.move (W.I p), W.M.exponent (W.I p)⟩)
        W.M.field W.M.gauge := by
  have hβ := H.exponent
  have hh := (D.level r).smallOld.isReferenceField_and_exists_isBoxFrame_gauge
    (β := (1 + ν.βd) / 2) D.large H.minimiser H.reference H.boxes hd.large
    (by linarith [hβ.1]) (by linarith [hβ.2]) hd.positive hd.lower hd.first hd.second hd.third
    (collars (g := g r)) hU hα hc hM 1
  rw [GField.gauge_one, (g r).first_eq, (g r).second_eq, (g r).third_eq] at hh
  have href : IsReferenceField S 𝔟.hG (H.CR * α) (restrict S.X U) := by
    rcases hS with rfl | rfl | rfl
    exacts [hh.1.1, hh.1.2.1, hh.1.2.2]
  have hf := first_finer (D := D) hs ht ho
  rw [← (g r).third_eq] at hf
  have hm := H.orbit.minimiserHyp_setting rfl H.minimiser.R₂_mul_M₁_le W.support
  rw [← H.radius₀, ← H.radius₁] at hm
  have hax (x) (hx : x ∈ (D.level r).Y) (m) (hm : m < (D.level r).m D.large x) :=
    base.axial x ((D.level s).Y₃_subset ((D.level s).X_subset_Y₃ (D.Y_subset_X hs hx))) m
      (hm.trans_le ((D.m_le_o hs hx).trans ((D.level s).o_le_m D.large x)))
  obtain ⟨Z, hZ, hb⟩ := W.centres S hS
  unfold Level.IsSetting at hS
  rw [← (g r).first_eq, ← (g r).second_eq, ← (g r).third_eq] at hS
  have Hs := Label.AreSmallOld.isFrameSetting_of_chain H.minimiser H.orbit H.radius₀ H.radius₁
    hd.positive hd.lower hd.first hd.second hd.third (collars (g := g r)) hf hm W.reference W.ref
    W.centre W.radius W.bound hax hS href (mul_nonneg (zero_le_one.trans H.one_le) hα) hZ hb
  exact ⟨Z, hZ, Hs.hasCollar₂.containsLayerBlocks Hs.minimiserHyp₂.two_mul_L_le,
    W.numbers.link Hs W.regular W.maps W.family W.nonneg W.base_le W.size W.source_le⟩

/-- Core `prop:membership-through`, first kind. Use `lem:frame-base` for the
gauges and the current. The first bound comes from the product on the whole
later domain and the third from the product at centres of the three settings. -/
theorem FrameInput.frame (W : FrameInput (D := D) (s := s) H r A Aℝ U F J α σ τ')
    {P : PairSpaceParams N C G} {ρ : EvaluationRadii} {v K₀ : ℝ}
    (hs : s < r) (ht : ¬ T.second s) (hd : D.Domains r (g r))
    (base : D.BaseAt s (g s) ν A Aℝ U F KΛ t τ)
    (hU : IsUnitRegularOn C.toScales 𝔟.hG (D.level r).Y (D.units r) α U.toConfig)
    (hα : 0 ≤ α) (hc : α ≤ H.cR)
    (hM : α ≤ H.J.B₃ * (H.J.a₁v * H.J.R₂ * H.J.M₁ / (54 * C.M)))
    (hσ : 0 ≤ σ) (hv : 0 ≤ v) (hn : StrictAnti fun j : Fin (R + 1) ↦ T.n j)
    (hm : ∀ j < r, (O j).Moves P ρ v K₀) {B : E → Form1 N C.size}
    (he : ∀ p ∈ A, EqOnBondsIn (D.level r).Y
      (expMul (C.spacing 0 : ℂ) (B p) U.toConfig)
      (expMul (C.spacing 0 : ℂ) (J p) (expMul (C.spacing 0 : ℂ) (F p) U.toConfig)))
    (hp : ∀ p ∈ A, ∀ x a b, D.Test r x a b →
      Nonempty (ProductAt O ρ v r U.toConfig (B p) a b ((1 + ν.βd) / 2) x σ)) :
    D.Frame r ν A Aℝ U B τ' := by
  have hI := W.maps.isChainLinkMap.isFlowFamily W.rate W.link W.family W.base_small W.source_small
  have hy := subset_thirdSetting_of_first (D := D) hs ht
  refine frame_of_productAt hs ht W.family.real_subset ?_ ?_ (W.atSetting (g := g) hs ht
    (hn hs).le hd base hU hα hc hM) W.numbers.one (mul_nonneg (zero_le_one.trans H.one_le) hα)
    hσ W.small W.coeff W.half hv hn hm
    (fun p h x hx ↦ hp p h x _ _ (.inl ⟨hx, rfl, rfl⟩))
    (fun p h S hS x hx ↦ hp p h x _ _ (.inr ⟨S, hS, hx, rfl, rfl⟩))
  · intro p h c hc
    rw [he p h c hc, W.field p h]
    exact congrArg (fun u ↦ expU ((Complex.I * (C.spacing 0 : ℂ)) •
      W.M.field ⟨(W.I p).toFlowBase, W.M.move (W.I p), W.M.exponent (W.I p)⟩ c.1 c.2) * u)
      (W.config p h c (bondsIn_mono hy hc))
  · intro p h c hc
    have hb := bondsIn_mono (hy.trans (Source).Y_subset_X) hc
    have hreal := W.maps.isCollarFlowMap.real W.τ _ (hI.isFlowArgument p (hI.real_subset h))
      (hI.config_mem p h) (hI.gauge_mem p h) (hI.move_mem p h) (hI.exponent_mem p h)
    exact expMul_apply_mem_carrier _ (hreal.2 c hb) (hI.config_mem p h c hb)

end ThroughFormation.Geometry

end CoreLean.WilsonLoop
